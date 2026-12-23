import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.StellarHomInverse
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomSquares

/-!
# The squares of identities and composites of morphisms of stellar algebras

At both elbows the squares of an identity morphism are the squares with identity sides, and those
of a composite are the composites of the squares, along the comparisons of tensor products with
identities and with composites.
-/

universe u

namespace Canon.StellarHom

open CategoryTheory Bicategory MulOpposite Alg2
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B C : Alg2 k} {S : StellarStructure A}
  {T : StellarStructure B} {U : StellarStructure C}

/-- The square of an identity at the elbow is the action of the algebra. -/
theorem evIso_id (S : StellarStructure A) :
    (StellarHom.id S).evIso.hom =
      (tensorId A A).hom ▷ evMor S.context ≫ (λ_ (evMor S.context)).hom := by
  let := (StellarHom.id S).genEv; let := (StellarHom.id S).genHom
  have := (StellarHom.id S).isGenerating_genEv; have := (StellarHom.id S).isGenerating_genHom
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨y, m, x⟩, p, q⟩ := t
  obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
  obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
  obtain ⟨p, rfl⟩ := (idElt A).surjective p
  obtain ⟨q, rfl⟩ := (idElt A).surjective q
  refine ((StellarHom.id S).app_evIso _ m _ _ _).trans ?_
  refine Eq.trans ?_ (((app_comp _ _ _).trans (congrArg (app (λ_ (evMor S.context)).hom)
    (app_whiskerRight_cmk _ _ (tensorId A A).hom _ _))).trans
    (app_leftUnitor_hom_cmk (evMor S.context) _ (p ⊗ₜ[k] q))).symm
  refine congrArg (evElt S.context) ?_
  refine Eq.trans ?_ (congrArg (fun n => evAct S.context (p ⊗ₜ q) n)
    (app_transferId_homIso S.context y m x)).symm
  refine (congrArg₂ (fun a b => evAct S.context (a ⊗ₜ[k] b) m) (unitPairing_id x p)
    (unitPairing_id y q)).trans ?_
  simp only [evAct_tmul, ← ract_lact, ← lact_mul, ← ract_mul, opLin_mul]

/-- The square of an identity at the turned elbow is the action of the algebra. -/
theorem coevIso_id (S : StellarStructure A) :
    (StellarHom.id S).coevIso.hom ≫ coevMor S.context ◁ (tensorId A A).hom ≫
        (ρ_ (coevMor S.context)).hom = 𝟙 _ := by
  let := (StellarHom.id S).genCoev
  have := (StellarHom.id S).isGenerating_genCoev
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨p, n, q⟩ := t
  obtain ⟨p, rfl⟩ := (idElt A).surjective p
  obtain ⟨q, rfl⟩ := (idElt A).surjective q
  refine (app_comp _ _ _).trans ((congrArg (app (coevMor S.context ◁ (tensorId A A).hom ≫
    (ρ_ (coevMor S.context)).hom)) ((StellarHom.id S).coevMap_coevName _ _ n)).trans ?_)
  refine ((app_comp _ _ _).trans (congrArg (app (ρ_ (coevMor S.context)).hom)
    (app_whiskerLeft_cmk _ _ (tensorId A A).hom _ _))).trans
    ((app_rightUnitor_hom_cmk (coevMor S.context) (p ⊗ₜ[k] q) _).trans ?_)
  refine (lact_coevElt S.context p q n).trans (congrArg (coevElt S.context) ?_)
  rw [← ract_lact]
  exact (app_transferId_invIso S.context p n q).symm

variable (f : StellarHom S T) (g : StellarHom T U)

/-- The names of the elements of the last elbow are quintuples: two triples, one inside the
other. -/
@[reducible]
noncomputable def genEvComp : Gen (evMor U.context) where
  carrier := space f.context.inv × space g.context.inv × space S.context.hom ×
    space f.context.inv × space g.context.inv
  gen t := g.evName t.2.1 (app f.iso.homIso.hom
    (transferMk f.context S.context t.1 t.2.2.1 t.2.2.2.1)) t.2.2.2.2

lemma isGenerating_genEvComp : letI := f.genEvComp g; IsGenerating (evMor U.context) := by
  let := f.genEvComp g
  refine ⟨fun {motive} zero add h x => ?_⟩
  obtain ⟨n, rfl⟩ := (evElt U.context).surjective x
  obtain ⟨z, rfl⟩ : ∃ z, app g.iso.homIso.hom z = n := ⟨_, app_hom_app_inv g.iso.homIso n⟩
  induction z using transferMk_induction with
  | zero => simpa using zero
  | add z z' hz hz' => simpa using add _ _ hz hz'
  | mk yg m' xg =>
    obtain ⟨w, rfl⟩ : ∃ w, app f.iso.homIso.hom w = m' := ⟨_, app_hom_app_inv f.iso.homIso m'⟩
    change motive (g.evNameMap yg (app f.iso.homIso.hom w) xg)
    induction w using transferMk_induction with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using zero
    | add w w' hw hw' => simpa only [map_add, LinearMap.add_apply] using add _ _ hw hw'
    | mk yf m xf =>
      have h' := h 1 (yf, yg, m, xf, xg)
      rwa [lact_one] at h'

/-- The square of a composite at the elbow is the composite of the squares. -/
theorem evIso_comp :
    (α_ f.pairHom g.pairHom (evMor U.context)).hom ≫ f.pairHom ◁ g.evIso.hom ≫ f.evIso.hom =
      (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom ▷
        evMor U.context ≫ (f.comp g).evIso.hom := by
  let := f.genEvComp g; let := f.genHom; let := g.genHom
  have := f.isGenerating_genEvComp g; have := f.isGenerating_genHom; have := g.isGenerating_genHom
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨⟨yf, yg, m, xf, xg⟩, ⟨p', q'⟩, p, q⟩ := t
  refine ((app_comp _ _ _).trans (congrArg (app (f.pairHom ◁ g.evIso.hom ≫ f.evIso.hom))
    (app_associator_hom_cmk f.pairHom g.pairHom (evMor U.context)
      (g.evName yg (app f.iso.homIso.hom (transferMk f.context S.context yf m xf)) xg)
      (g.pairElt p' q') (f.pairElt p q)))).trans ?_
  refine ((app_comp _ _ _).trans (congrArg (app f.evIso.hom)
    ((app_whiskerLeft_cmk _ _ g.evIso.hom _ _).trans (congrArg
      (fun z => cmk f.pairHom (evMor T.context) z (f.pairElt p q))
        (g.app_evIso yg _ xg p' q'))))).trans ?_
  refine (congrArg (app f.evIso.hom) (congrArg
    (fun z => cmk f.pairHom (evMor T.context) z (f.pairElt p q))
      ((ract_evElt T.context _ _ _).symm.trans (f.lact_ract_evName yf xf m _ _)))).trans ?_
  refine (f.app_evIso _ m _ p q).trans (Eq.trans ?_ ((app_comp _ _ _).trans
    (congrArg (app (f.comp g).evIso.hom) ((app_whiskerRight_cmk _ _ _ _ _).trans (congrArg₂
      (fun u v => cmk (f.comp g).pairHom (evMor U.context) u v)
        (congrArg (evElt U.context) (app_compIso f g yf yg m xf xg).symm)
        (app_tensorComp f.context.hom f.context.hom g.context.hom g.context.hom p' q' p q))))).symm)
  refine Eq.trans ?_ ((f.comp g).app_evIso (transMkInv f.context g.context yf yg) m
    (transMkInv f.context g.context xf xg) (cmk f.context.hom g.context.hom p' p)
    (cmk f.context.hom g.context.hom q' q)).symm
  exact congrArg (fun w => evElt S.context (evAct S.context w m))
    (congrArg₂ (fun a b => a ⊗ₜ[k] b) (unitPairing_transMk f.context g.context p' p xf xg).symm
      (unitPairing_transMk f.context g.context q' q yf yg).symm)

/-- The names of the elements of the last turned elbow are quintuples: two triples, one inside the
other. -/
@[reducible]
noncomputable def genCoevComp : Gen (coevMor U.context) where
  carrier := space f.context.hom × space g.context.hom × space S.context.inv ×
    space f.context.hom × space g.context.hom
  gen t := g.coevName t.2.1 (app f.iso.invIso.hom
    (transferMkInv f.context S.context t.1 t.2.2.1 t.2.2.2.1)) t.2.2.2.2

lemma isGenerating_genCoevComp : letI := f.genCoevComp g; IsGenerating (coevMor U.context) := by
  let := f.genCoevComp g
  refine ⟨fun {motive} zero add h x => ?_⟩
  obtain ⟨n, rfl⟩ := (coevElt U.context).surjective x
  obtain ⟨z, rfl⟩ : ∃ z, app g.iso.invIso.hom z = n := ⟨_, app_hom_app_inv g.iso.invIso n⟩
  induction z using transferMkInv_induction with
  | zero => simpa using zero
  | add z z' hz hz' => simpa using add _ _ hz hz'
  | mk pg n' qg =>
    obtain ⟨w, rfl⟩ : ∃ w, app f.iso.invIso.hom w = n' := ⟨_, app_hom_app_inv f.iso.invIso n'⟩
    change motive (coevElt U.context (app g.iso.invIso.hom
      (transferMkInvMap g.context T.context pg (app f.iso.invIso.hom w) qg)))
    induction w using transferMkInv_induction with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using zero
    | add w w' hw hw' => simpa only [map_add, LinearMap.add_apply] using add _ _ hw hw'
    | mk pf n qf =>
      have h' := h 1 (pf, pg, n, qf, qg)
      rwa [lact_one] at h'

/-- The square of a composite at the turned elbow is the composite of the squares. -/
theorem coevIso_comp :
    g.coevIso.hom ≫ f.coevIso.hom ▷ g.pairHom ≫
        (α_ (coevMor S.context) f.pairHom g.pairHom).hom ≫ coevMor S.context ◁
          (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom =
      (f.comp g).coevIso.hom := by
  let := f.genCoevComp g
  have := f.isGenerating_genCoevComp g
  refine hom₂_ext_gen fun t => ?_
  obtain ⟨pf, pg, n, qf, qg⟩ := t
  refine (app_comp _ _ _).trans ((congrArg (app (f.coevIso.hom ▷ g.pairHom ≫
    (α_ (coevMor S.context) f.pairHom g.pairHom).hom ≫ coevMor S.context ◁
      (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom))
    (g.coevMap_coevName pg qg _)).trans ?_)
  refine (app_comp _ _ _).trans ((congrArg (app ((α_ (coevMor S.context) f.pairHom g.pairHom).hom ≫
    coevMor S.context ◁
      (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom))
    ((app_whiskerRight_cmk _ _ f.coevIso.hom _ _).trans
      (congrArg (cmk _ g.pairHom (g.pairElt pg qg)) (f.coevMap_coevName pf qf n)))).trans ?_)
  refine (app_comp _ _ _).trans ((congrArg (app (coevMor S.context ◁
    (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom))
      (app_associator_hom_cmk _ _ _ _ _ _)).trans
    ((app_whiskerLeft_cmk _ _ _ _ _).trans ?_))
  refine (congrArg (fun w => cmk (coevMor S.context) (f.comp g).pairHom w (coevElt S.context n))
    (app_tensorComp f.context.hom f.context.hom g.context.hom g.context.hom pg qg pf qf)).trans ?_
  refine ((f.comp g).coevMap_coevName (cmk f.context.hom g.context.hom pg pf)
    (cmk f.context.hom g.context.hom qg qf) n).symm.trans ?_
  exact congrArg (app (f.comp g).coevIso.hom)
    (congrArg (coevElt U.context) (app_compIso_invIso f g pf pg n qf qg))

/-- The square of an identity at the elbow is that with identity sides. -/
theorem isNatural_evSquare_id (S : StellarStructure A) :
    BicatSquare.IsNatural (StellarHom.id S).evSquare (BicatSquare.idSides (evMor S.context))
      (tensorId A A).hom (𝟙 _) := by
  have e : (StellarHom.id S).evSquare = whiskerRightIso (tensorId A A) (evMor S.context) ≪≫
      λ_ (evMor S.context) ≪≫ (ρ_ (evMor S.context)).symm := by
    ext1
    exact (congrArg (· ≫ _) (evIso_id S)).trans (Category.assoc _ _ _)
  rw [e]
  simp only [BicatSquare.IsNatural, Bicategory.whiskerLeft_id]
  simp
  exact (Category.comp_id _).symm

/-- The square of an identity at the turned elbow is that with identity sides. -/
theorem isNatural_coevSquare_id (S : StellarStructure A) :
    BicatSquare.IsNatural (StellarHom.id S).coevSquare (BicatSquare.idSides (coevMor S.context))
      (𝟙 _) (tensorId A A).hom := by
  have e : (StellarHom.id S).coevIso.hom ≫ coevMor S.context ◁ (tensorId A A).hom =
      (ρ_ (coevMor S.context)).inv := by
    rw [← cancel_mono (ρ_ (coevMor S.context)).hom, Category.assoc, Iso.inv_hom_id]
    exact coevIso_id S
  simp only [BicatSquare.IsNatural]
  refine Eq.trans ?_ ((congrArg ((λ_ (coevMor S.context)).hom ≫ ·) e.symm).trans
    (Category.assoc _ _ _).symm)
  simp

/-- The square of a composite at the elbow is the composite of the squares. -/
theorem isNatural_evSquare_comp :
    BicatSquare.IsNatural (f.comp g).evSquare (BicatSquare.comp f.evSquare g.evSquare)
      (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).inv (λ_ (𝟙 _)).inv := by
  have e : (BicatSquare.comp f.evSquare g.evSquare).hom =
      (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom ▷
        evMor U.context ≫ (f.comp g).evIso.hom ≫ (ρ_ (evMor S.context)).inv ≫
          evMor S.context ◁ (λ_ (𝟙 (unit : Alg2 k))).inv := by
    refine Eq.trans ?_ ((congrArg (· ≫ (ρ_ (evMor S.context)).inv ≫
      evMor S.context ◁ (λ_ (𝟙 (unit : Alg2 k))).inv) (evIso_comp f g)).trans
        (Category.assoc _ _ _))
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  simp only [BicatSquare.IsNatural]
  rw [e]
  erw [inv_hom_whiskerRight_assoc]
  exact (Category.assoc _ _ _).symm

/-- The square of a composite at the turned elbow is the composite of the squares. -/
theorem isNatural_coevSquare_comp :
    BicatSquare.IsNatural (f.comp g).coevSquare (BicatSquare.comp f.coevSquare g.coevSquare)
      (λ_ (𝟙 _)).inv (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).inv := by
  have e : (λ_ (𝟙 (unit : Alg2 k))).inv ▷ coevMor U.context ≫
      (BicatSquare.comp f.coevSquare g.coevSquare).hom =
        (λ_ (coevMor U.context)).hom ≫ g.coevIso.hom ≫ f.coevIso.hom ▷ g.pairHom ≫
          (α_ (coevMor S.context) f.pairHom g.pairHom).hom := by
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  simp only [BicatSquare.IsNatural]
  rw [e, ← cancel_mono (coevMor S.context ◁
    (tensorComp f.context.hom f.context.hom g.context.hom g.context.hom).hom)]
  simp only [Category.assoc]
  erw [coevIso_comp f g, whiskerLeft_inv_hom, Category.comp_id]
  rfl

end Canon.StellarHom
