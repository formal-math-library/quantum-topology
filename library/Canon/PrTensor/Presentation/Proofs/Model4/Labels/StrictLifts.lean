import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices

/-!
# Lifting invertible edges along a comparison

Invertible edges below lift to equivalences with given start when they do so exactly in a weakly
equivalent diagram where restriction at the vertices is a Kan fibration as well: the pairs of an
edge below and a start above then have the same components in both.

* `BraidedDualizability.BrTensModel.hasLiftingProperty_invertibleArrowsOver_of_comparison`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Canon

/-- An edge of vertices with an inverse is invertible. -/
theorem isInvertibleEdge_of_isEquivalenceEdge {Z : SimplicialSpace.{u}} {f : (Z _⦋1⦌) _⦋0⦌}
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := Z.levelVertices) f)) :
    Z.IsInvertibleEdge f := by
  obtain ⟨I⟩ := h
  exact ⟨⟨I.homInvId.simplex, Z.levelVertices.δ 1 f, congrArg SSet.π₀.mk I.homInvId.d₂,
      congrArg SSet.π₀.mk I.homInvId.d₁⟩,
    I.invHomId.simplex, Z.levelVertices.δ 0 f, congrArg SSet.π₀.mk I.invHomId.d₀,
      congrArg SSet.π₀.mk I.invHomId.d₁⟩

variable {Z₀ Z₀' Z Z' : SimplicialSpace.{u}} {F₀ : Z₀ ⟶ Z₀'} {F : Z ⟶ Z'}

/-- Edges below starting at the image of an object lift to equivalences if they do so exactly in a
weakly equivalent diagram in which restriction at the vertices is a Kan fibration. -/
theorem hasLiftingProperty_invertibleArrowsOver_of_comparison
    (hF : SimplicialSpace.IsDiscreteFibration F) (hd : Z.IsDiscretelyFibrant)
    (hd' : Z'.IsDiscretelyFibrant) (hZ : Z.IsSegalSpace)
    (hq : Fibration (F.app (op ⦋0⦌))) (hq₀ : Fibration (F₀.app (op ⦋0⦌)))
    [SSet.KanComplex (Z'.obj (op ⦋1⦌))] [SSet.KanComplex (Z'.obj (op ⦋0⦌))]
    [SSet.KanComplex (Z₀'.obj (op ⦋1⦌))] [SSet.KanComplex (Z₀'.obj (op ⦋0⦌))]
    [SSet.KanComplex (Z₀.obj (op ⦋0⦌))]
    (α : Z₀ ⟶ Z) (β : Z₀' ⟶ Z') (hαβ : α ≫ F = F₀ ≫ β)
    (hα : IsWeakEquivalence (α.app (op ⦋0⦌))) (hβ₁ : IsWeakEquivalence (β.app (op ⦋1⦌)))
    (hβ₀ : IsWeakEquivalence (β.app (op ⦋0⦌)))
    (hlift : ∀ (x : (Z₀ _⦋0⦌) _⦋0⦌) (e : (Z₀' _⦋1⦌) _⦋0⦌),
      (Z₀'.δ 1).app _ e = (F₀.app _).app _ x →
      ∃ f : (Z₀ _⦋1⦌) _⦋0⦌, (Z₀.δ 1).app _ f = x ∧ (F₀.app _).app _ f = e ∧
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (X := Z.levelVertices) ((α.app _).app _ f))) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap F)) := by
  refine SSet.hasLiftingProperty_invertibleArrowsOver_of_edge fun x e hxe ↦ ?_
  let d := Z'.map (SimplexCategory.δ (1 : Fin 2)).op
  let q := F.app (op ⦋0⦌)
  let d₀ := Z₀'.map (SimplexCategory.δ (1 : Fin 2)).op
  let q₀ := F₀.app (op ⦋0⦌)
  let Φ : Z.obj (op ⦋1⦌) ⟶ pullback d q :=
    pullback.lift (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op) (F.naturality _).symm
  have : Fibration Φ := hF.fibration_lift_map _
  have : Fibration d := hd'.fibration_map _
  have := hZ.isKan (op ⦋0⦌)
  have := hZ.isKan (op ⦋1⦌)
  have : SSet.KanComplex (pullback d q) := by
    have := fibration_pullback_snd d q
    exact isFibrant_of_fibration (pullback.snd d q)
  -- both fibre products are homotopy fibre products over the vertices
  have wd : d₀ ≫ β.app (op ⦋0⦌) = β.app (op ⦋1⦌) ≫ d := β.naturality _
  have wq : q₀ ≫ β.app (op ⦋0⦌) = α.app (op ⦋0⦌) ≫ q :=
    (NatTrans.congr_app hαβ (op ⦋0⦌)).symm
  let Ψ : pullback d₀ q₀ ⟶ pullback d q :=
    pullback.map d₀ q₀ d q (β.app _) (α.app _) (β.app _) wd wq
  let j₀ := homotopyFiberProduct.lift (pullback.snd d₀ q₀) (pullback.fst d₀ q₀)
    pullback.condition.symm
  let j := homotopyFiberProduct.lift (pullback.snd d q) (pullback.fst d q) pullback.condition.symm
  have hj₀ : IsWeakEquivalence j₀ := by
    have : Fibration q₀ := hq₀
    exact isWeakEquivalence_pullback_lift _ _ (IsPullback.of_hasPullback d₀ q₀).flip
  have hj : IsWeakEquivalence j := by
    have : Fibration q := hq
    exact isWeakEquivalence_pullback_lift _ _ (IsPullback.of_hasPullback d q).flip
  have hΨ : IsWeakEquivalence Ψ := by
    refine (IsWeakEquivalence.comp_iff_left hj).1 ?_
    have e : Ψ ≫ j = j₀ ≫ hofibMap wq wd := by
      refine Eq.trans ?_ (homotopyFiberProduct.lift_hofibMap _ wq wd).symm
      exact (homotopyFiberProduct.comp_lift Ψ _).trans
        (homotopyFiberProduct.lift_congr (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _))
    rw [e]
    exact hj₀.comp (isWeakEquivalence_hofibMap wq wd hα hβ₁ hβ₀)
  obtain ⟨p, hp₁, hp₂⟩ : ∃ p : (pullback d q) _⦋0⦌,
      (pullback.fst d q).app _ p = e ∧ (pullback.snd d q).app _ p = x := by
    let p := pullback.lift (f := d) (g := q) (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hxe))
    refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩ <;> rw [← SSet.yonedaEquiv_comp] <;>
      simp only [p, pullback.lift_fst, pullback.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := hΨ.bijective_mapπ₀.2 (SSet.π₀.mk p)
  obtain ⟨p₀, rfl⟩ := c.mk_surjective
  obtain ⟨f₀, hf₀, hf₀', hf₀e⟩ := hlift ((pullback.snd d₀ q₀).app _ p₀)
    ((pullback.fst d₀ q₀).app _ p₀)
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := d₀) (g := q₀)) (op ⦋0⦌)) p₀)
  let f := (α.app _).app (op ⦋0⦌) f₀
  let Φ₀ : Z₀.obj (op ⦋1⦌) ⟶ pullback d₀ q₀ :=
    pullback.lift (F₀.app (op ⦋1⦌)) (Z₀.map (SimplexCategory.δ 1).op) (F₀.naturality _).symm
  have eΦ : Φ₀ ≫ Ψ = α.app _ ≫ Φ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Φ₀, Ψ, Φ, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact (NatTrans.congr_app hαβ (op ⦋1⦌)).symm
    · simp only [Φ₀, Ψ, Φ, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact α.naturality _
  have hΦ₀ : Φ₀.app _ f₀ = p₀ := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← hf₀']
      exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.lift_fst (f := d₀) (g := q₀) (F₀.app (op ⦋1⦌))
          (Z₀.map (SimplexCategory.δ 1).op) (F₀.naturality _).symm) (op ⦋0⦌)) f₀)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, ← hf₀]
      exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.lift_snd (f := d₀) (g := q₀) (F₀.app (op ⦋1⦌))
          (Z₀.map (SimplexCategory.δ 1).op) (F₀.naturality _).symm) (op ⦋0⦌)) f₀)
  have hfp : SSet.π₀.mk (Φ.app _ f) = SSet.π₀.mk p := by
    rw [← hc, SSet.mapπ₀_mk, ← hΦ₀]
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app eΦ (op ⦋0⦌)) f₀).symm
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq hfp
  obtain ⟨y, hy, hy'⟩ := exists_lift_edge Φ f 1 E.edge E.src_eq
  let s := (Z.obj (op ⦋1⦌)).δ 0 y
  have hsp : Φ.app _ s = p := by
    simp only [s, SimplicialObject.δ, NatTrans.naturality_apply, hy']
    exact E.tgt_eq
  have hfs : SSet.π₀.mk f = SSet.π₀.mk s := SSet.π₀.sound (SSet.Edge.mk y hy rfl)
  refine ⟨s, ?_, ?_, hd.isEquivalenceEdge_of_isInvertibleEdge hZ ?_⟩
  · rw [← hp₂, ← hsp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (f := d) (g := q) (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op)
        (F.naturality _).symm) _) s).symm
  · rw [← hp₁, ← hsp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (f := d) (g := q) (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op)
        (F.naturality _).symm) _) s).symm
  · obtain ⟨⟨a, z, ha, hz⟩, b, z', hb, hz'⟩ := isInvertibleEdge_of_isEquivalenceEdge hf₀e
    exact ⟨⟨a, z, ha.trans hfs, hz⟩, b, z', hb.trans hfs, hz'⟩

end BraidedDualizability.BrTensModel
