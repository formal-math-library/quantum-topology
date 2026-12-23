/-
Tests for the sheaf of an equivariant module.
-/
import Canon.CharacterStack.QCoh.Sanity
import Canon.Lemmas.Published5.SheafEquivalence
import Canon.Lemmas.Published5.SheafIso
import Canon.Published5.EquivariantModule.Sanity
import Canon.Published5.EquivariantSheaf

/-!
# Tests for the sheaf of an equivariant module

* over a point whose torsor has a section, the sheaf of `M` has as its module the extension of
  scalars of `M` along the value of the map to the representation variety at the section
  (`nonempty_iso_extendScalars`); over the point of a homomorphism `σ` it is the extension of
  scalars along the evaluation at `σ` (`nonempty_iso_trivialPoint`);
* the sheaf of the ring of functions on the representation variety is the structure sheaf
  (`nonempty_iso_structureSheaf`);
* for the group with one element, the sheaf of a representation has the representation as its module
  over the trivial torsor over a point, and the automorphisms of the torsor act on it through the
  representation (`exists_addEquiv_act`);
* every quasi-coherent sheaf on the quotient stack is the sheaf of an equivariant module, and the
  maps of the sheaves are the maps of the equivariant modules (`toSheaf_isEquivalence`).
-/

namespace Published5.EquivariantModule

noncomputable section

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]

/-- The sections of the sheaf of `M` over a point `y` with a section `s` of its torsor are the
extension of scalars of `M` along the value of the map to the representation variety at `s`. -/
theorem nonempty_iso_extendScalars (M : EquivariantModule k H Γ) (y : HomQuotientPoint k H Γ R)
    (s : y.torsor.carrier →ₐ[k] R) (hs : ∀ r, s (y.torsor.str r) = r) :
    Nonempty ((toSheaf.obj M).module (HomQuotientStack.of y) ≅
      (ModuleCat.extendScalars (s.comp (HomCoordinateRing.eval y.rep)).toRingHom).obj
        (ModuleCat.of (HomCoordinateRing k H Γ) M.rep.carrier)) := by
  let f : HomCoordinateRing k H Γ →+* R := (s.comp (HomCoordinateRing.eval y.rep)).toRingHom
  let : Algebra (HomCoordinateRing k H Γ) R := f.toAlgebra
  let φ : y.torsor.carrier →ₐ[HomCoordinateRing k H Γ] R :=
    { s with commutes' := fun _ => rfl }
  let E : ModuleCat.{u} R := ModuleCat.of R (R ⊗[HomCoordinateRing k H Γ] M.rep.carrier)
  let j : Pullback M y →+ E := (φ.toLinearMap.rTensor M.rep.carrier).toAddMonoidHom
  have hj : ∀ (b : y.torsor.carrier) n, j (b • n) = s b • j n := rTensor_smul φ
  have hE : ∀ (X : Type u) [AddCommGroup X] [Module R X] (g : Pullback M y →+ X),
      (∀ (b : y.torsor.carrier) n, g (b • n) = s b • g n) → ∃! h : E →ₗ[R] X, ∀ n, h (j n) = g n :=
    fun X _ _ g hg => existsUnique_lift_rTensor φ g hg
  have h := Invariants.bijective_comp_val (Pullback.isSemilinear_coact M y)
    (Pullback.coassoc_coact M y) (Pullback.counit_coact M y) s hs j hj hE
  let e₁ : Invariants (Pullback.isSemilinear_coact M y) ≃ₗ[R] E := .ofBijective
    { toFun := fun n => j (Invariants.val _ n)
      map_add' := fun m n => by rw [map_add, map_add]
      map_smul' := fun r n => by
        rw [Invariants.val_smul, hj, hs]
        rfl } h
  let t : M.rep.carrier →ₛₗ[f] E :=
    { toFun := fun m => (1 : R) ⊗ₜ m
      map_add' := fun m n => tmul_add _ _ _
      map_smul' := fun a m => by
        rw [← smul_tmul, Algebra.smul_def, mul_one]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl }
  have hb : IsBaseChange R (TensorProduct.mk (HomCoordinateRing k H Γ) R M.rep.carrier 1) :=
    TensorProduct.isBaseChange _ _ _
  have ht := (BasedCategory.QCoh.isIso_extendScalars_iff_existsUnique f
    (ModuleCat.of (HomCoordinateRing k H Γ) M.rep.carrier) E t).2 fun P g => by
      let : Module (HomCoordinateRing k H Γ) P := Module.compHom P f
      have : IsScalarTower (HomCoordinateRing k H Γ) R P := .of_algebraMap_smul fun _ _ => rfl
      let g' : M.rep.carrier →ₗ[HomCoordinateRing k H Γ] P := { g with map_smul' := g.map_smulₛₗ }
      exact ⟨hb.lift g', hb.lift_eq g', fun h hh => hb.algHom_ext _ _ fun m =>
        (hh m).trans (hb.lift_eq g' m).symm⟩
  exact ⟨e₁.toModuleIso ≪≫ (@asIso _ _ _ _ _ ht).symm⟩

/-- The sections of the sheaf of `M` over the point of a homomorphism `σ` are the extension of
scalars of `M` along the evaluation of functions at `σ`. -/
theorem nonempty_iso_trivialPoint (M : EquivariantModule k H Γ) (σ : Γ →* Points k H R) :
    Nonempty ((toSheaf.obj M).module (HomQuotientStack.of (trivialPoint σ)) ≅
      (ModuleCat.extendScalars (HomCoordinateRing.eval σ).toRingHom).obj
        (ModuleCat.of (HomCoordinateRing k H Γ) M.rep.carrier)) := by
  have h : Torsor.unitSection.comp (HomCoordinateRing.eval (conjugates σ)) =
      HomCoordinateRing.eval σ := HomCoordinateRing.algHom_ext fun γ => by
    rw [Points.map_comp, HomCoordinateRing.map_eval_universal,
      HomCoordinateRing.map_eval_universal, conjugates_apply, map_mul, map_mul, map_inv,
      Torsor.map_unitSection_universalPoint, ← Points.map_comp, Torsor.unitSection_comp_trivialStr,
      Points.map_id, inv_one, one_mul, mul_one]
  rw [← h]
  exact nonempty_iso_extendScalars M (trivialPoint σ) Torsor.unitSection
    (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr)

variable (k H Γ) in
/-- The functions on the representation variety, as an equivariant module. -/
def regular : EquivariantModule k H Γ where
  rep := functions k H Γ
  module := inferInstanceAs (Module (HomCoordinateRing k H Γ) (HomCoordinateRing k H Γ))
  isScalarTower := inferInstanceAs
    (IsScalarTower k (HomCoordinateRing k H Γ) (HomCoordinateRing k H Γ))
  coact_smul f g := (map_mul (conjugation k H Γ) f g).trans (tensorSMul_eq_mul _ _).symm

/-- The function one is an invariant element of the pullback of the functions to a torsor. -/
def regularOne (y : HomQuotientPoint k H Γ R) :
    Invariants (Pullback.isSemilinear_coact (regular k H Γ) y) :=
  ⟨(1 : y.torsor.carrier) ⊗ₜ (1 : HomCoordinateRing k H Γ), by
    refine (diagonalCoact_inclusion (B := y.torsor.carrier) (conjugation k H Γ) y.torsor.coact
      (regular k H Γ).rep.coact (coact_algebraMap y) (regular k H Γ).coact_smul
      (1 : HomCoordinateRing k H Γ)).trans ?_
    exact congrArg _ (map_one (conjugation k H Γ))⟩

/-- The restriction of the function one along a map of points. -/
theorem restrict_regularOne {S : Type u} [CommRing S] [Algebra k S] {x : HomQuotientPoint k H Γ S}
    {y : HomQuotientPoint k H Γ R} {f : S →ₐ[k] R} {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier}
    (hφ : HomQuotientPoint.IsHom f x y φ) :
    restrict (regular k H Γ) hφ (regularOne x) = regularOne y := by
  refine Invariants.val_injective (Pullback.isSemilinear_coact (regular k H Γ) y) ?_
  change torsorMap hφ 1 ⊗ₜ[HomCoordinateRing k H Γ] (1 : HomCoordinateRing k H Γ) = _
  rw [map_one]
  rfl

/-- The invariant functions on a torsor are the functions on the base. -/
theorem bijective_smul_regularOne (y : HomQuotientPoint k H Γ R) :
    Function.Bijective fun r : R => r • regularOne y := by
  let : Algebra R y.torsor.carrier := y.torsor.str.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R y.torsor.carrier := y.torsor.faithfullyFlat
  let v : Invariants (Pullback.isSemilinear_coact (regular k H Γ) y) →ₗ[R]
      Pullback (regular k H Γ) y :=
    { Invariants.val _ with map_smul' := fun r n => algebraMap_smul y.torsor.carrier r n.1 }
  have hv : IsBaseChange y.torsor.carrier v := Invariants.isBaseChange_val _ rfl
    (Pullback.coassoc_coact _ y) (Pullback.counit_coact _ y) v fun _ => rfl
  let g : R →ₗ[R] Invariants (Pullback.isSemilinear_coact (regular k H Γ) y) :=
    LinearMap.toSpanSingleton _ _ (regularOne y)
  let e : y.torsor.carrier ≃ₗ[y.torsor.carrier] Pullback (regular k H Γ) y :=
    (AlgebraTensorModule.rid (HomCoordinateRing k H Γ) y.torsor.carrier
      y.torsor.carrier).symm
  have hg : IsBaseChange R g := by
    refine isBaseChange_of_faithfullyFlat hv
      (.of_equiv (AlgebraTensorModule.rid R _ y.torsor.carrier ≪≫ₗ e) fun r => ?_)
    rw [LinearEquiv.trans_apply, AlgebraTensorModule.rid_tmul]
    refine (congrArg e (Algebra.smul_def r 1)).trans ((e.map_smul _ _).trans ?_)
    rfl
  have hg' : ⇑g = hg.equiv ∘ (TensorProduct.lid R R).symm := funext fun r => by simp
  change Function.Bijective g
  rw [hg']
  exact hg.equiv.bijective.comp (TensorProduct.lid R R).symm.bijective

/-- The sheaf of the functions on the representation variety is the structure sheaf. -/
theorem nonempty_iso_structureSheaf :
    Nonempty (BasedCategory.QCoh.structureSheaf (HomQuotientStack k H Γ) ≅
      toSheaf.obj (regular k H Γ)) := by
  let α : BasedCategory.QCoh.structureSheaf (HomQuotientStack k H Γ) ⟶
      toSheaf.obj (regular k H Γ) :=
    ⟨fun y => LinearMap.toSpanSingleton _ _ (regularOne y.2), fun {x y} φ r =>
      ((restrict (regular k H Γ) φ.2).map_smulₛₗ r (regularOne x.2)).trans
        (congrArg (φ.1.1.hom r • ·) (restrict_regularOne φ.2)) |>.symm⟩
  have := isIso_of_bijective_app α fun y => bijective_smul_regularOne y.2
  exact ⟨asIso α⟩

section Action

/-- Evaluation at the unit section after the action of a point `a` of the group scheme, or after the
translation by `a`, is evaluation at `a`. -/
theorem lift_comp_trivialCoact (a : Points k H k) :
    (Algebra.TensorProduct.lift Torsor.unitSection a.hom fun _ _ => Commute.all _ _).comp
      (Torsor.trivialCoact k H k) = Torsor.unitSection.comp (Torsor.translate a) := by
  let e : (k ⊗[k] H) ⊗[k] H →ₐ[k] k :=
    Algebra.TensorProduct.lift Torsor.unitSection a.hom fun _ _ => Commute.all _ _
  have h₁ : Points.map e (Torsor.pointInner (k := k) (H := H) k) = 1 := by
    rw [← Torsor.map_unitSection_universalPoint (k := k) (H := H) (R := k)]
    exact Points.ext fun h => by simp [e, Torsor.pointInner, Torsor.universalPoint]
  have h₂ : Points.map e (Torsor.pointOuter (k := k) (H := H) k) = a :=
    Points.ext fun h => by simp [e, Torsor.pointOuter]
  refine Torsor.algHom_ext_trivial (Subsingleton.elim _ _) ?_
  rw [Points.map_comp, Torsor.map_trivialCoact_universalPoint, map_mul, h₁, h₂, Points.map_comp,
    Torsor.map_translate_universalPoint, map_mul, Torsor.map_unitSection_universalPoint,
    ← Points.map_comp, Torsor.unitSection_comp_trivialStr, Points.map_id, one_mul, mul_one]

variable [Subsingleton Γ] (M : EquivariantModule k H Γ)

/-- The evaluation at the unit section, for the group with one element. -/
def valueAtUnit : Pullback M (trivialPoint (1 : Γ →* Points k H k)) →ₗ[k] M.rep.carrier :=
  let _ : Algebra (HomCoordinateRing k H Γ) k :=
    (HomCoordinateRing.eval (1 : Γ →* Points k H k)).toAlgebra
  have : IsScalarTower (HomCoordinateRing k H Γ) k M.rep.carrier :=
    .of_algebraMap_smul fun f m => by
      obtain ⟨c, rfl⟩ := surjective_algebraMap k H Γ f
      change (HomCoordinateRing.eval (1 : Γ →* Points k H k)) (algebraMap k _ c) • m = _
      rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul]
  let u : (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier →ₐ[HomCoordinateRing k H Γ] k :=
    { (Torsor.unitSection : k ⊗[k] H →ₐ[k] k) with
      commutes' := fun f => by
        obtain ⟨c, rfl⟩ := surjective_algebraMap k H Γ f
        change Torsor.unitSection (HomCoordinateRing.eval (conjugates (1 : Γ →* Points k H k))
          (algebraMap k _ c)) = HomCoordinateRing.eval (1 : Γ →* Points k H k) (algebraMap k _ c)
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes] }
  ((LinearMap.id : M.rep.carrier →ₗ[HomCoordinateRing k H Γ] M.rep.carrier).liftBaseChange
    k).comp (u.toLinearMap.rTensor M.rep.carrier |>.restrictScalars k)

/-- The evaluation at the unit section is semilinear. -/
theorem valueAtUnit_smul (b : (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier)
    (n : Pullback M (trivialPoint (1 : Γ →* Points k H k))) :
    valueAtUnit M (b • n) = Torsor.unitSection (k := k) (H := H) (R := k) b • valueAtUnit M n := by
  let L₁ : Pullback M (trivialPoint (1 : Γ →* Points k H k)) →+ M.rep.carrier :=
    (valueAtUnit M).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ b)
  let L₂ : Pullback M (trivialPoint (1 : Γ →* Points k H k)) →+ M.rep.carrier :=
    (DistribSMul.toAddMonoidHom _ (Torsor.unitSection (k := k) (H := H) (R := k) b)).comp
      (valueAtUnit M).toAddMonoidHom
  change L₁ n = L₂ n
  induction n using TensorProduct.induction_on with
  | zero => exact L₁.map_zero.trans L₂.map_zero.symm
  | add z w hz hw => exact (L₁.map_add z w).trans ((congrArg₂ _ hz hw).trans (L₂.map_add z w).symm)
  | tmul c m =>
    exact (congrArg (· • m) (map_mul (Torsor.unitSection (k := k) (H := H) (R := k)) b c)).trans
      (mul_smul _ _ _)

/-- The evaluation of a product at two points. -/
theorem rid_tensorSMul {B V N : Type u} [CommRing B] [Algebra k B] [AddCommGroup V] [Module k V]
    [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N] (i : V →ₗ[k] N)
    (v : N →ₗ[k] V) (u : B →ₐ[k] k) (a : H →ₐ[k] k) (hv : ∀ b w, v (b • i w) = u b • w)
    (x : B ⊗[k] H) (w : V ⊗[k] H) :
    TensorProduct.rid k V (a.toLinearMap.lTensor V
        (v.rTensor H (tensorSMul x (i.rTensor H w)))) =
      Algebra.TensorProduct.lift u a (fun _ _ => Commute.all _ _) x •
        TensorProduct.rid k V (a.toLinearMap.lTensor V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b h =>
      simp only [LinearMap.rTensor_tmul, tensorSMul_tmul, hv, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, map_mul, Algebra.TensorProduct.lift_tmul,
        smul_smul]
      rw [mul_right_comm, mul_comm (u b)]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_smul]
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]

/-- The evaluation at the unit section is compatible with the actions. -/
theorem act_valueAtUnit (a : Points k H k)
    {φ : k ⊗[k] H →ₐ[k] k ⊗[k] H} (hφ : HomQuotientPoint.IsHom (AlgHom.id k k)
      (trivialPoint (1 : Γ →* Points k H k)) (trivialPoint (1 : Γ →* Points k H k)) φ)
    (ha : φ = Torsor.translate a) (z : Pullback M (trivialPoint (1 : Γ →* Points k H k))) :
    TensorProduct.rid k _ (a.hom.toLinearMap.lTensor _
        (M.rep.coact (valueAtUnit M (Pullback.map M hφ z)))) =
      TensorProduct.rid k _ (a.hom.toLinearMap.lTensor _
        ((valueAtUnit M).rTensor H (Pullback.coact M _ z))) := by
  let A : M.rep.carrier ⊗[k] H →ₗ[k] M.rep.carrier :=
    (TensorProduct.rid k _).toLinearMap ∘ₗ a.hom.toLinearMap.lTensor _
  let L₁ : Pullback M (trivialPoint (1 : Γ →* Points k H k)) →ₗ[k] M.rep.carrier :=
    A ∘ₗ M.rep.coact ∘ₗ valueAtUnit M ∘ₗ Pullback.map M hφ
  let L₂ : Pullback M (trivialPoint (1 : Γ →* Points k H k)) →ₗ[k] M.rep.carrier :=
    A ∘ₗ (valueAtUnit M).rTensor H ∘ₗ Pullback.coact M _
  change L₁ z = L₂ z
  induction z using TensorProduct.induction_on with
  | zero => exact L₁.map_zero.trans L₂.map_zero.symm
  | add z w hz hw => exact (L₁.map_add z w).trans ((congrArg₂ _ hz hw).trans (L₂.map_add z w).symm)
  | tmul b m =>
    let u : (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier →ₐ[k] k := Torsor.unitSection
    refine Eq.trans ?_ (rid_tensorSMul _ (valueAtUnit M) u a.hom ?_ _ _).symm
    · change A (M.rep.coact (Torsor.unitSection (φ b) • m)) = _ • A (M.rep.coact m)
      rw [map_smul, map_smul, ha]
      exact congrArg (· • _) (AlgHom.congr_fun (lift_comp_trivialCoact a) b).symm
    · exact fun b w => congrArg (valueAtUnit M)
        (tmul_eq_smul_inclusion (k := k)
          (B := (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier) b w).symm

/-- For the group with one element, the sheaf of a representation has the representation as its
module over the trivial torsor over `Spec k`, and the restriction along the translation by a point
`a` of the group scheme is the inverse of the action of `a`. -/
theorem exists_addEquiv_act (M : EquivariantModule k H Γ) :
    ∃ e : (toSheaf.obj M).module (HomQuotientStack.of (trivialPoint (1 : Γ →* Points k H k))) ≃+
        M.rep.carrier,
      ∀ (φ : HomQuotientStack.of (trivialPoint (1 : Γ →* Points k H k)) ⟶
          HomQuotientStack.of (trivialPoint 1)) (a : Points k H k),
        φ.1.2 = Torsor.translate a → ∀ n, TensorProduct.rid k _ (a.hom.toLinearMap.lTensor _
          (M.rep.coact (e ((toSheaf.obj M).map φ n)))) = e n := by
  let u : (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier →ₐ[k] k := Torsor.unitSection
  have hj : ∀ (b : (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier)
      (n : Pullback M (trivialPoint 1)), (valueAtUnit M).toAddMonoidHom (b • n) =
        u b • (valueAtUnit M).toAddMonoidHom n := valueAtUnit_smul M
  have h := Invariants.bijective_comp_val
    (Pullback.isSemilinear_coact M (trivialPoint (1 : Γ →* Points k H k)))
    (Pullback.coassoc_coact M _) (Pullback.counit_coact M _) u
    (AlgHom.congr_fun Torsor.unitSection_comp_trivialStr) (valueAtUnit M).toAddMonoidHom hj
    fun X _ _ g hg => by
      let i : M.rep.carrier →ₗ[k] Pullback M (trivialPoint (1 : Γ →* Points k H k)) :=
        inclusion k (HomCoordinateRing k H Γ) (trivialPoint 1).torsor.carrier M.rep.carrier
      have h₁ : ∀ m : M.rep.carrier, valueAtUnit M (i m) = m := fun m =>
        (congrArg (· • m) (map_one (Torsor.unitSection (k := k) (H := H) (R := k)))).trans
          (one_smul k m)
      let h : M.rep.carrier →ₗ[k] X :=
        { toFun := fun m => g (i m)
          map_add' := fun m n => by rw [map_add, map_add]
          map_smul' := fun c m => by
            rw [map_smul, ← algebraMap_smul (trivialPoint (1 : Γ →* Points k H k)).torsor.carrier c,
              hg, AlgHom.commutes]
            rfl }
      refine ⟨h, fun n => ?_, fun h' hh' => LinearMap.ext fun m => ?_⟩
      · let L := h.toAddMonoidHom.comp (valueAtUnit M).toAddMonoidHom
        change L n = g n
        induction n using TensorProduct.induction_on with
        | zero => exact L.map_zero.trans g.map_zero.symm
        | add z w hz hw =>
          exact (L.map_add z w).trans ((congrArg₂ _ hz hw).trans (g.map_add z w).symm)
        | tmul b m =>
          exact (h.map_smul (u b) m).trans <| (hg b (i m)).symm.trans <| congrArg g
            (tmul_eq_smul_inclusion (k := k) (B := (trivialPoint 1).torsor.carrier) b m).symm
      · exact (congrArg h' (h₁ m)).symm.trans (hh' (i m))
  refine ⟨AddEquiv.ofBijective ((valueAtUnit M).toAddMonoidHom.comp (Invariants.val
    (Pullback.isSemilinear_coact M (trivialPoint (1 : Γ →* Points k H k))))) h, fun φ a ha n => ?_⟩
  obtain ⟨⟨f, ψ⟩, hφ⟩ := φ
  obtain rfl : f = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)
  have key : ∀ m : Pullback M (trivialPoint (1 : Γ →* Points k H k)),
      Pullback.coact M _ m = m ⊗ₜ[k] (1 : H) → TensorProduct.rid k _ (a.hom.toLinearMap.lTensor _
        ((valueAtUnit M).rTensor H (Pullback.coact M _ m))) = valueAtUnit M m := fun m hm => by
    rw [hm, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one,
      TensorProduct.rid_tmul, one_smul]
  exact (act_valueAtUnit M a hφ ha n.1).trans (key n.1 n.2)

end Action

/-- The quasi-coherent sheaves on the quotient stack are the equivariant modules. -/
theorem toSheaf_isEquivalence :
    (toSheaf : EquivariantModule k H Γ ⥤ (HomQuotientStack k H Γ).QCoh).IsEquivalence :=
  isEquivalence_toSheaf

end

end Published5.EquivariantModule
