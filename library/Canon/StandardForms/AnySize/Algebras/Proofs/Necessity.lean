import Canon.StandardForms.AnySize.Algebras.Proofs.AdjointDualBasis
import Canon.StandardForms.AnySize.Algebras.Proofs.BarColumns
import Canon.StandardForms.AnySize.Algebras.Proofs.DualityReading
import Canon.CobordismGeneral.Algebras.Proofs.FromDuals
import Canon.StandardForms.AnySize.Algebras.Proofs.HomClauses
import Canon.StandardForms.AnySize.Algebras.Proofs.Model
import Canon.StandardForms.AnySize.Algebras.Proofs.ModelAdjoints
import Canon.StandardForms.AnySize.Algebras.Proofs.Objects

/-!
# Fully dualizable objects of the completed model, read in families

When the image of an object of the model in a completion is fully dualizable, the columns of the
bar construction of the families carry an adjunction whose first edge is a family equivalent to the
object, and the bimodules of the families underlying its unit and its counit have finite dual
bases over the algebras on their right, respectively on their left.

## Main results

* `StandardForms.AnySize.Algebras.exists_dualBases_of_isFullyDualizable`
* `StandardForms.AnySize.Algebras.exists_finiteSeparable_of_isFullyDualizable`: it is equivalent to
  the family of a finite separable algebra.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Cardinal

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- An equality of levels acts as the operator of their identity. -/
theorem eqToIso_level_inv (X : NUpleSimplicialSpace.{u + 1} 2) {K L : Fin 2 → SimplexCategory}
    (e : K = L) :
    (eqToIso (congrArg (fun J => X.obj (op J)) e)).inv = X.map (eqToHom e).op := by
  subst e
  simp

/-- Identities act as identities on the points of a level. -/
theorem map_isoNervePoint_of_eq_id (S : SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1}) {p : ℕ}
    {θ : ⦋p⦌ ⟶ ⦋p⦌} {ψ : ⦋0⦌ ⟶ ⦋0⦌} (hθ : θ = 𝟙 _) (hψ : ψ = 𝟙 _) (E : S.obj (op ⦋p⦌)) :
    ((isoNerveMap (S.map θ.op).toFunctor).app (op ⦋0⦌) ≫
        (isoNerve (S.obj (op ⦋p⦌))).map ψ.op).app (op ⦋0⦌) (isoNervePoint E) = isoNervePoint E := by
  subst hθ hψ
  simp only [op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact isoNerveMap_app_isoNervePoint _ E

/-- The point of the cells under an arrow of the model is the same point of families. -/
theorem doubleNerveCellsIso_zeroSliceEdgeIso_inv (S : SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1})
    (E : S.obj (op ⦋1⦌)) :
    (((doubleNerveCellsIso S).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((zeroSliceEdgeIso (doubleNerve S)).inv.app (op ⦋0⦌) (isoNervePoint E)) =
        isoNervePoint E := by
  have h := eqToIso_level_inv (doubleNerve S) cellIndexFunctor_one_two_eq
  change ((eqToIso (congrArg (fun J => (doubleNerve S).obj (op J))
    cellIndexFunctor_one_two_eq)).inv).app (op ⦋0⦌) (isoNervePoint E) = _
  rw [h]
  let f : (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1) :=
    eqToHom cellIndexFunctor_one_two_eq
  have h0 : f 0 = 𝟙 ⦋1⦌ := Functor.eqToHom_proj _ 0
  have h1 : f 1 = 𝟙 ⦋0⦌ := Functor.eqToHom_proj _ 1
  change ((doubleNerve S).map f.op).app (op ⦋0⦌) (isoNervePoint E) = _
  exact map_isoNervePoint_of_eq_id S h0 h1 E

/-- The object of a family, as a 1-morphism of the bar construction, is that family. -/
theorem deloopingCellsIso_deloopingArrow (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1})
    (F : (G.obj (1 : ℕ)).obj (op ⦋0⦌)) :
    (((deloopingCellsIso G).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow (gammaDoubleNerve G) (doubleNervePoint _ F)) = isoNervePoint F := by
  let K : Fin 2 → SimplexCategory := fun i => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) i.succ
  have h0 : toZero K 0 = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
  have h1 : toZero K 1 = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
  change ((doubleNerve (G.obj (1 : ℕ))).map (toZero K).op).app (op ⦋0⦌) (isoNervePoint F) = _
  exact map_isoNervePoint_of_eq_id (G.obj (1 : ℕ)) h0 h1 F

/-- The row of the bar construction at an edge of families. -/
theorem barRowsIso_hom_deloopingCellsIso_inv (E : Family k 1 1) :
    ((((deloopingCellsIso (familyFunctor k)).inv ≫ (barRowsIso (moritaModel k)).hom).app
      (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E) =
      isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E := by
  let f := ((barTailIso 1).app (⦋1⦌, ⦋1⦌)).inv
  have hf : ∀ j, ∃ h, f j = eqToHom h := fun j => by
    simp only [f, barTailIso, eqToIso.inv, Iso.app_inv, eqToHom_app]
    exact ⟨congrFun (Functor.congr_obj (Functor.pi_ext _ _ fun j => by
      induction j using Fin.cases with
      | zero => rfl
      | succ j => rfl) _) j, Functor.eqToHom_proj _ j⟩
  obtain ⟨_, h0⟩ := hf 0
  obtain ⟨_, h1⟩ := hf 1
  change ((doubleNerve ((familyFunctor k).obj (1 : ℕ))).map f.op).app (op ⦋0⦌) _ = _
  exact map_isoNervePoint_of_eq_id ((familyFunctor k).obj (1 : ℕ)) h0 h1 E

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2}

/-- **Necessity, before reading the algebra.** A fully dualizable image comes from an adjunction
in the columns of the families whose unit and counit have dual bases. -/
theorem exists_dualBases_of_isFullyDualizable (i : moritaModel k ⟶ C)
    (hi : ∀ m, IsCompletion (i.app m)) {x : ((moritaModel k).obj (1 : ℕ)).Obj}
    (hx : IsFullyDualizable C (objMap (i.app (1 : ℕ)) x)) :
    ∃ (ω : (((barColumns (familyFunctor k)) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((barColumns (familyFunctor k)) _⦋1⦌)) (F : Family k 1 0),
      UnitCounitCellOf (barColumns (familyFunctor k)) ω η ε ∧
      edgeOf (barColumns (familyFunctor k)) ω 0 1 =
        isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) F ∧
      IsEquivalentObj ((moritaModel k).obj (1 : ℕ))
        (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) F) x ∧
      (∀ E : Family k 1 1, columnArrow (S := (familyFunctor k).obj (1 : ℕ)) E = η →
        ∃ (n : ℕ) (y : Fin n → ((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1))
          (g : Fin n → (((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1) →ₗ[k]
            ((onlyChain k 1).obj E).car 1 1 le_rfl)),
          (∀ i m b, g i (((onlyChain k 1).obj E).comp (Fin.zero_le 1) le_rfl m b) =
            ((onlyChain k 1).obj E).comp le_rfl le_rfl (g i m) b) ∧
          ∀ m, ∑ i, ((onlyChain k 1).obj E).comp (Fin.zero_le 1) le_rfl (y i) (g i m) = m) ∧
      ∀ E : Family k 1 1, columnArrow (S := (familyFunctor k).obj (1 : ℕ)) E = ε →
        ∃ (n : ℕ) (z : Fin n → ((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1))
          (f : Fin n → (((onlyChain k 1).obj E).car 0 1 (Fin.zero_le 1) →ₗ[k]
            ((onlyChain k 1).obj E).car 0 0 le_rfl)),
          (∀ i a m, f i (((onlyChain k 1).obj E).comp le_rfl (Fin.zero_le 1) a m) =
            ((onlyChain k 1).obj E).comp le_rfl le_rfl a (f i m)) ∧
          ∀ m, ∑ i, ((onlyChain k 1).obj E).comp le_rfl (Fin.zero_le 1) (f i m) (z i) = m := by
  have hA := fun m => (isSegalCategories_familyFunctor k).isSymmetricMonoidal_gammaDoubleNerve.1 m
  obtain ⟨ω, η, ε, a, hcell, hω, hax, hη, hε⟩ := exists_unitCounitCellOf_of_isFullyDualizable i hA
    hi (fun m x y => isWeakEquivalence_homSpaceMap_app_of_isCompletion (hi m)
      (isCompleteNFoldSegal_homSpace_doubleNerve liftsIsoPairs_familyFunctor x y) _) hx
  let φ := (barRowsIso (moritaModel k)).inv ≫ (deloopingCellsIso (familyFunctor k)).hom
  obtain ⟨F, rfl⟩ := (bijective_doubleNervePoint ((familyFunctor k).obj (1 : ℕ))).2 a
  have hF : edgeOf (barColumns (familyFunctor k))
      (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 0 1 =
        isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌)) F := by
    rw [edgeOf_map, hω, ← barRowsIso_deloopingArrow]
    refine Eq.trans ?_ (deloopingCellsIso_deloopingArrow (familyFunctor k) F)
    exact congrArg ((((deloopingCellsIso (familyFunctor k)).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app
      (op ⦋0⦌)) (congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (deloopingArrow (moritaModel k) (doubleNervePoint _ F)))
      (barRowsIso (moritaModel k)).hom_inv_id)
  have hread : ∀ (u : HoArrow ((barRows (moritaModel k)) _⦋1⦌)) (E : Family k 1 1),
      columnArrow (S := (familyFunctor k).obj (1 : ℕ)) E = u.map (φ.app (op ⦋1⦌)) →
      ∃ g, SSet.π₀.mk ((zeroSliceEdgeIso ((moritaModel k).obj (1 : ℕ))).hom.app (op ⦋0⦌) g) =
          HoArrow.edgeClass u ∧
        (((doubleNerveCellsIso ((familyFunctor k).obj (1 : ℕ))).hom.app (op ⦋1⦌)).app
          (op ⦋0⦌)).app (op ⦋0⦌) g =
            isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E := by
    intro u E hE
    refine ⟨(zeroSliceEdgeIso ((moritaModel k).obj (1 : ℕ))).inv.app (op ⦋0⦌)
      (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E), ?_,
      doubleNerveCellsIso_zeroSliceEdgeIso_inv ((familyFunctor k).obj (1 : ℕ)) E⟩
    have h : SSet.π₀.mk (isoNervePoint (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E) =
        SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)) (HoArrow.edgeClass u) :=
      (HoArrow.edgeClass_ofEdge _).symm.trans ((congrArg HoArrow.edgeClass hE).trans
        (edgeClass_map _ u))
    have hψ : ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)) ≫
        (((deloopingCellsIso (familyFunctor k)).inv ≫ (barRowsIso (moritaModel k)).hom).app
          (op ⦋1⦌)).app (op ⦋1⦌) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app]
      simp [φ]
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ ((((deloopingCellsIso (familyFunctor k)).inv ≫
      (barRowsIso (moritaModel k)).hom).app (op ⦋1⦌)).app (op ⦋1⦌))) h).trans ?_)
    · refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
      refine congrArg SSet.π₀.mk (Eq.trans ?_ (barRowsIso_hom_deloopingCellsIso_inv E).symm)
      exact congrArg (fun t : ((moritaModel k).obj (1 : ℕ)).zeroSlice _⦋1⦌ ⟶
          ((moritaModel k).obj (1 : ℕ)).zeroSlice _⦋1⦌ => t.app (op ⦋0⦌) (isoNervePoint
        (C := ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋1⦌)) E))
          (zeroSliceEdgeIso ((moritaModel k).obj (1 : ℕ))).inv_hom_id
    · obtain ⟨p, hp⟩ := (HoArrow.edgeClass u).mk_surjective
      rw [← hp]
      refine (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ p)).trans ((SSet.mapπ₀_mk _ _).trans ?_)
      exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) p) hψ)
  refine ⟨_, _, _, F, hcell.map φ, hF, hax, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := hread η E hE
    obtain ⟨r, hr⟩ := exists_isAdjointPair_chain_right i (hi (1 : ℕ)) hg' (hη g hg)
    exact Chain.exists_dualBasis_of_isAdjointPair hr
  · obtain ⟨g, hg, hg'⟩ := hread ε E hE
    obtain ⟨l, hl⟩ := exists_isAdjointPair_chain_left i (hi (1 : ℕ)) hg' (hε g hg)
    exact Chain.exists_leftDualBasis_of_isAdjointPair hl

/-- **Necessity.** An object of the model whose image in a completion is fully dualizable is
equivalent to the family of a finite separable algebra. -/
theorem exists_finiteSeparable_of_isFullyDualizable (i : moritaModel k ⟶ C)
    (hi : ∀ m, IsCompletion (i.app m)) {x : ((moritaModel k).obj (1 : ℕ)).Obj}
    (hx : IsFullyDualizable C (objMap (i.app (1 : ℕ)) x)) :
    ∃ F : Family k 1 0, Module.Finite k F.objAlg.carrier ∧
      Frobenius.IsSeparableAlgebra k F.objAlg.carrier ∧
      IsEquivalentObj ((moritaModel k).obj (1 : ℕ))
        (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) F) x := by
  obtain ⟨ω, η, ε, F, h, hF, hFx, hη, hε⟩ := exists_dualBases_of_isFullyDualizable i hi hx
  obtain ⟨hfin, hsep⟩ := finite_and_isSeparableAlgebra_of_unitCounitCellOf h hF hη hε
  exact ⟨F, hfin, hsep, hFx⟩

end StandardForms.AnySize.Algebras
