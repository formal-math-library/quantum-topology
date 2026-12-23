/-
The values of the edges of new objects are the pinned edges of their vertices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Reading

/-!
# Values of the edges of new objects

The edge of a new object, read as a family over the point and evaluated there, is the pinned edge
of its vertex of the point fibre: its paths are the path at the source and the constant path at
the target.

## Main results

* `BraidedDualizability.FFT.mapPoint_pinnedι_valuePoint`, `valuePoint_eq_of_components`
* `BraidedDualizability.FramedPart.mapPoint_powerEval_pointEdge`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The cell of the value of a point family. -/
theorem mapPoint_pinnedι_valuePoint {a : ℕ} (z : (Δ[0] : SSet.{u}) ⟶ (Y _⦋a⦌) _⦋0⦌)
    (q : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌))
    (γ : Fin (a + 1) → ((Δ[0] : SSet.{u}) ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))
    (h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0)
    (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1) :
    mapPoint (pinnedι Y) (valuePoint z q γ h₀ h₁) = SSet.yonedaEquiv z :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _))

/-- The value of a point family over a vertex is the pin with the same components. -/
theorem valuePoint_eq_of_components (z : (Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌)
    (q : Fin 1 → ((Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌))
    (γ : Fin 1 → ((Δ[0] : SSet.{u}) ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))
    (h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0)
    (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1)
    (φ : Δ[0] ⟶ hoPullback (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))
      (((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)))
    (ez : φ ≫ hoPullback.fst _ _ = z)
    (eq : φ ≫ hoPullback.snd _ _ = valueMarks q)
    (eγ : φ ≫ hoPullback.path _ _ =
      γ 0 ≫ (ihom Δ[1]).map (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    valuePoint z q γ h₀ h₁ = SSet.yonedaEquiv φ := by
  refine congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_)
  · exact (hoPullback.mk_fst _ _ _ _ _).trans ez.symm
  · exact (hoPullback.mk_snd _ _ _ _ _).trans eq.symm
  · refine (hoPullback.mk_path _ _ _ _ _).trans (Eq.trans ?_ eγ.symm)
    refine Eq.trans ?_ (congrArg (· ≫ _) (ofHom_swapPath_evalPoint (γ 0)))
    refine Eq.trans ?_ (pathSpace.ofHom_map _ _).symm
    refine congrArg pathSpace.ofHom (vertexPower.hom_ext fun v => ?_)
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (vertexPower.lift_π _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg ((swapPath (γ 0) ≫ evalPoint _) ≫ ·)
      (vertexPower.lift_π _ _).symm)
    have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := Subsingleton.elim _ _
    exact (Category.comp_id _).symm.trans (congrArg ((swapPath (γ 0) ≫ evalPoint _) ≫ ·)
      (show 𝟙 _ = (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op).app (op ⦋0⦌) by
        rw [e, op_id, Y.map_id]; rfl))

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

open FFT (valueMarks)

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}

/-- **The value of the edge of a new object is the pinned edge of its vertex.** -/
theorem mapPoint_powerEval_pointEdge (r : (Δ[0] : SSet.{u}) ⟶ Q.obj m)
    (q : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ (((A.obj m).cells 1) _⦋0⦌) _⦋0⦌))
    (γ : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ pathSpace ((((A.obj m).cells 1) _⦋0⦌) _⦋0⦌)))
    (h₀ : ∀ v, pointEdgeMap (τ := τ) r ≫ FFT.vertexMap _ v = γ v ≫ pathSpace.ev _ 0)
    (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1) (eγ₀ : γ 0 = pointStartMap (τ := τ) r)
    (eγ₁ : γ 1 = (pointEdgeMap (τ := τ) r ≫ FFT.vertexMap _ (1 : Fin 2)) ≫ pathSpace.const _)
    (eq₀ : q 0 = SSet.const (baseVertex A e m))
    (eq₁ : q 1 = pointEdgeMap (τ := τ) r ≫ FFT.vertexMap _ (1 : Fin 2)) :
    mapPoint (Bridge.pinnedMap (FFT.powerEval ((A.obj m).cells 1) FFT.pointVertexZero))
        (FFT.pinnedPowerPoint (pointEdgeMap (τ := τ) r) q γ h₀ h₁) =
      pointEdge ((τ.app m).app (op ⦋0⦌) (SSet.yonedaEquiv r)) := by
  let Y := (A.obj m).cells 1
  let z₀ := (τ.app m).app (op ⦋0⦌) (SSet.yonedaEquiv r)
  have hz : SSet.const z₀ = r ≫ τ.app m := SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_const _).trans (SSet.yonedaEquiv_comp _ _).symm)
  have hcell : SSet.yonedaEquiv (pointEdgeMap (τ := τ) r) = pointCell z₀ :=
    (SSet.yonedaEquiv_comp _ _).trans (NatTrans.comp_app_apply _ _ _ _)
  have hmap : ∀ v : Fin 1, (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app (op ⦋0⦌) = 𝟙 _ := by
    intro v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ from Subsingleton.elim _ _, op_id, Y.map_id]
    rfl
  have hface : ∀ (i : Fin 2) {z' : (Δ[0] : SSet.{u}) ⟶ (Y _⦋0⦌) _⦋0⦌},
      pointEdgeMap (τ := τ) r ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) = z' →
      ∀ h₀' h₁', levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (mapPoint (Bridge.pinnedMap (FFT.powerEval Y FFT.pointVertexZero))
          (FFT.pinnedPowerPoint (pointEdgeMap (τ := τ) r) q γ h₀ h₁)) =
      FFT.valuePoint z' (fun _ => q i) (fun _ => γ i) h₀' h₁' := by
    intro i z' ez h₀' h₁'
    refine (levelMap_mapPoint _ _ _).trans ((congrArg (mapPoint _)
      (FFT.levelMap_pinnedPowerPoint _ _ _ h₀ h₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ez
        (fun _ => rfl) (fun _ => rfl) h₀' h₁')).trans ?_)
    exact FFT.mapPoint_powerEval_pinnedPowerPoint _ _ _ h₀' h₁'
  refine pinned_edge_ext ?_ ?_ ?_
  · refine Eq.trans ?_ (hcell.trans (mapPoint_pinnedι_pointEdge z₀).symm)
    exact (congrArg (mapPoint _) (FFT.mapPoint_powerEval_pinnedPowerPoint _ _ _ h₀ h₁)).trans
      (FFT.mapPoint_pinnedι_valuePoint _ _ _ h₀ h₁)
  · refine (levelMap_ends _).1.symm.trans ((hface 0 rfl
      (fun v => ?_) (fun v => h₁ 0)).trans (Eq.trans ?_ (startOf_pointEdge z₀).symm))
    · exact (congrArg (_ ≫ ·) (hmap v)).trans ((Category.comp_id _).trans (h₀ 0))
    refine (FFT.valuePoint_eq_of_components _ _ _ _ _
      (r ≫ τ.app m ≫ startPinMap A e m) ?_ ?_ ?_).trans ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (r ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_
        (Category.assoc _ _ _).symm))
      refine congrArg (τ.app m ≫ ·) ((hoPullback.map_fst _ _ _ rfl
        (const_comp_vertexLeg (baseVertex A e m))).trans ?_)
      exact congrArg (hoPullback.fst _ _ ≫ ·) (endMap_app (m := m) (1 : Fin 2))
    · refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (τ.app m ≫ ·) (hoPullback.map_snd _ _ _ rfl
          (const_comp_vertexLeg (baseVertex A e m)))))).trans ?_)
      refine vertexPower.hom_ext fun v => ?_
      refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
      rw [eq₀, SSet.yonedaEquiv_const]
      simp only [Category.assoc]
      refine (congrArg (fun t => r ≫ τ.app m ≫ hoPullback.snd _ _ ≫ t)
        (vertexPower.lift_π _ _)).trans ?_
      exact (congrArg (fun t => r ≫ τ.app m ≫ t) (SSet.comp_const _ _)).trans
        ((congrArg (r ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (τ.app m ≫ ·) (hoPullback.map_path _ _ _ rfl
          (const_comp_vertexLeg (baseVertex A e m)))))).trans ?_)
      rw [eγ₀]
      simp only [pointStartMap, Category.assoc]
      rfl
    · exact ((congrArg (· ≫ startPinMap A e m) hz.symm).trans
        (SSet.const_comp _ _) |> fun h =>
          (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans h))).trans
          (SSet.yonedaEquiv_const _)
  · have hend : pointEdgeMap (τ := τ) r ≫ FFT.vertexMap Y (1 : Fin 2) =
        SSet.const (pointEnd z₀) := by
      refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
      refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ hcell).trans ?_)
      exact (levelMap_ends (pointCell z₀)).2.trans (pointEnd_eq z₀).symm
    refine (levelMap_ends _).2.symm.trans ((hface 1 rfl (fun v => ?_) (fun v => h₁ 1)).trans
      (Eq.trans ?_ (endOf_pointEdge z₀).symm))
    · exact (congrArg (_ ≫ ·) (hmap v)).trans ((Category.comp_id _).trans (h₀ 1))
    refine FFT.valuePoint_eq_of_components _ _ _ _ _
      (hoPullback.lift (const_comp_vertexLeg (pointEnd z₀))) ?_ ?_ ?_
    · exact (hoPullback.lift_fst _).trans hend.symm
    · refine (hoPullback.lift_snd _).trans (vertexPower.hom_ext fun v => ?_)
      refine (vertexPower.lift_π _ _).trans (Eq.trans ?_ (vertexPower.lift_π _ _).symm)
      rw [eq₁, hend, SSet.yonedaEquiv_const]
    · refine (hoPullback.lift_path _).trans ?_
      rw [eγ₁, hend]
      simp only [Category.assoc]
      exact congrArg (SSet.const (pointEnd z₀) ≫ ·) (pathSpace.const_map _).symm

end BraidedDualizability.FramedPart

end
