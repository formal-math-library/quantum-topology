import Canon.Skein.Cluster.FockGoncharov.Scheme
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.SpacesAndSchemes


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace MonomialGluing

instance nonempty_top {X : Scheme.{0}} [IrreducibleSpace X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, Set.mem_univ _⟩⟩

theorem appTop_germ {Z Y : Scheme.{0}} [IrreducibleSpace Z] [IrreducibleSpace Y] (f : Z ⟶ Y)
    [IsOpenImmersion f] (x : Γ(Y, ⊤)) :
    Z.germToFunctionField ⊤ (f.appTop x) =
      f.functionFieldPullback.hom (Y.germToFunctionField ⊤ x) := by
  have h := f.germ_stalkMap ⊤ (genericPoint Z) (Set.mem_univ _)
  have h' := congrArg (fun k => k.hom x) h
  simp only [CommRingCat.comp_apply] at h'
  change Z.presheaf.germ (f ⁻¹ᵁ ⊤) _ _ (f.app ⊤ x) = _
  rw [← h', Scheme.Hom.functionFieldPullback, CommRingCat.comp_apply]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr, Scheme.germToFunctionField]
  exact congrArg (fun k => k.hom x) (Y.presheaf.germ_stalkSpecializes (U := ⊤) (Set.mem_univ _)
    (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f))).symm

theorem ext_of_germ {Z : Scheme.{0}} [IsIntegral Z] {R : CommRingCat.{0}} (a b : Z ⟶ Spec R)
    (h : ∀ x, Z.germToFunctionField ⊤ (a.appTop x) = Z.germToFunctionField ⊤ (b.appTop x)) :
    a = b := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  exact Z.germToFunctionField_injective ⊤ (h x)

theorem comp_eq_of_functionFieldPullback {Z Y₁ Y₂ : Scheme.{0}} [IsIntegral Z]
    [IrreducibleSpace Y₁] [IrreducibleSpace Y₂] {R : CommRingCat.{0}} [IrreducibleSpace (Spec R)]
    (p : Z ⟶ Y₁) (q : Y₁ ⟶ Spec R) (p' : Z ⟶ Y₂) (q' : Y₂ ⟶ Spec R) [IsOpenImmersion p]
    [hq : IsOpenImmersion q] [IsOpenImmersion p'] [hq' : IsOpenImmersion q']
    (h : ∀ F, p.functionFieldPullback.hom (q.functionFieldPullback.hom F) =
      p'.functionFieldPullback.hom (q'.functionFieldPullback.hom F)) : p ≫ q = p' ≫ q' := by
  refine ext_of_germ _ _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, appTop_germ, appTop_germ, appTop_germ, appTop_germ]
  exact h _

variable {Λ Λ₁ Λ₂ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Λ₁]
  [Module.Free ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]

instance isFractionRing_laurentInt :
    IsFractionRing (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℤ Λ))

theorem functionFieldEquiv_algebraMap (r : AddMonoidAlgebra ℤ Λ) :
    latticeTorus.functionFieldEquiv Λ
        (algebraMap (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField r) =
      algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField
        (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ) r) := by
  let _ : Algebra (AddMonoidAlgebra ℤ Λ) (torusScheme ℚ Λ).functionField :=
    ((algebraMap (AddMonoidAlgebra ℚ Λ) _).comp
      (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ))).toAlgebra
  unfold latticeTorus.functionFieldEquiv
  exact AlgEquiv.commutes _ r

theorem algebraMap_eq_germ (r : AddMonoidAlgebra ℤ Λ) :
    algebraMap (AddMonoidAlgebra ℤ Λ) (torusScheme ℤ Λ).functionField r =
      (torusScheme ℤ Λ).germToFunctionField ⊤
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ Λ))).inv r) :=
  rfl

def monomialRing (e : Λ₂ ≃+ Λ₁) : AddMonoidAlgebra ℤ Λ₂ ≃+* AddMonoidAlgebra ℤ Λ₁ :=
  (AddMonoidAlgebra.domCongr ℤ ℤ e).toRingEquiv

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem mapRingHom_monomialRing (e : Λ₂ ≃+ Λ₁) (r : AddMonoidAlgebra ℤ Λ₂) :
    AddMonoidAlgebra.mapRingHom Λ₁ (Int.castRingHom ℚ) (monomialRing e r) =
      AddMonoidAlgebra.domCongr ℚ ℚ e (AddMonoidAlgebra.mapRingHom Λ₂ (Int.castRingHom ℚ) r) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single v a =>
    simp only [monomialRing, RingEquiv.coe_mk, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    exact (congrArg (AddMonoidAlgebra.map _) (AddMonoidAlgebra.domCongr_single _ _ _)).trans
      (AddMonoidAlgebra.map_single _ _ _)

def monomialMap (e : Λ₂ ≃+ Λ₁) : torusScheme ℤ Λ₁ ⟶ torusScheme ℤ Λ₂ :=
  Spec.map (RingEquiv.toCommRingCatIso (monomialRing e)).hom

instance isIso_monomialMap (e : Λ₂ ≃+ Λ₁) : IsIso (monomialMap e) := by
  unfold monomialMap; infer_instance

theorem monomialMap_functionFieldPullback (e : Λ₂ ≃+ Λ₁)
    (F : (torusScheme ℤ Λ₂).functionField) :
    latticeTorus.functionFieldEquiv Λ₁ ((monomialMap e).functionFieldPullback.hom F) =
      latticeTorus.monomialPullback e (latticeTorus.functionFieldEquiv Λ₂ F) := by
  have : (latticeTorus.functionFieldEquiv Λ₁).toRingHom.comp
      (monomialMap e).functionFieldPullback.hom =
      (latticeTorus.monomialPullback e).toRingHom.comp
        (latticeTorus.functionFieldEquiv Λ₂).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℤ Λ₂))
      (RingHom.ext fun r => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have hg : (monomialMap e).functionFieldPullback.hom (algebraMap _ _ r) =
        algebraMap _ _ (monomialRing e r) := by
      rw [algebraMap_eq_germ, algebraMap_eq_germ, ← appTop_germ]
      congr 1
      change ((Scheme.ΓSpecIso _).inv ≫ (monomialMap e).appTop) r = _
      rw [monomialMap, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    rw [hg, functionFieldEquiv_algebraMap, functionFieldEquiv_algebraMap,
      mapRingHom_monomialRing]
    exact (latticeTorus.monomialPullback_algebraMap e _).symm
  exact RingHom.congr_fun this F

end MonomialGluing

namespace AlgebraicGeometry.PositiveSpace

open MonomialGluing

variable (X : PositiveSpace.{0}) (α₀ : X.G)

structure MonomialTransitions where
  equiv : ∀ c : Σ α : X.G, α ⟶ α₀, (X.ψ.obj α₀).Λ ≃+ (X.ψ.obj c.1).Λ
  pullback_eq : ∀ c : Σ α : X.G, α ⟶ α₀,
    (X.ψ.map c.2).pullback = latticeTorus.monomialPullback (equiv c)

variable {X α₀}

def MonomialTransitions.chart (M : X.MonomialTransitions α₀) (c : Σ α : X.G, α ⟶ α₀) :
    torusScheme ℤ (X.ψ.obj c.1).Λ ⟶ torusScheme ℤ (X.ψ.obj α₀).Λ :=
  monomialMap (M.equiv c)

instance MonomialTransitions.isIso_chart (M : X.MonomialTransitions α₀)
    (c : Σ α : X.G, α ⟶ α₀) : IsIso (M.chart c) :=
  isIso_monomialMap _

theorem MonomialTransitions.chart_functionFieldPullback (M : X.MonomialTransitions α₀)
    (c : Σ α : X.G, α ⟶ α₀) (F : (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField) :
    latticeTorus.functionFieldEquiv _ ((M.chart c).functionFieldPullback.hom F) =
      (X.ψ.map c.2).pullback (latticeTorus.functionFieldEquiv _ F) := by
  rw [M.pullback_eq c]
  exact monomialMap_functionFieldPullback (M.equiv c) F

theorem MonomialTransitions.pullback_chart (M : X.MonomialTransitions α₀)
    (c d : Σ α : X.G, α ⟶ α₀) (F : (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField) :
    latticeTorus.functionFieldEquiv _ ((M.chart d).functionFieldPullback.hom F) =
      (X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _ ((M.chart c).functionFieldPullback.hom F)) := by
  rw [M.chart_functionFieldPullback, M.chart_functionFieldPullback]
  have h : X.ψ.map (d.2 ≫ Groupoid.inv c.2) ≫ X.ψ.map c.2 = X.ψ.map d.2 := by
    rw [← Functor.map_comp, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  exact (congrArg (fun g => PositiveBirationalIso.pullback g
    (latticeTorus.functionFieldEquiv _ F)) h).symm

def MonomialTransitions.gluedScheme (M : X.MonomialTransitions α₀) : X.GluedScheme α₀ where
  toScheme := torusScheme ℤ (X.ψ.obj α₀).Λ
  chart c := M.chart c
  isOpenImmersion c := inferInstance
  iSup_opensRange := eq_top_iff.2 fun x _ =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨⟨α₀, 𝟙 α₀⟩, (inv (M.chart ⟨α₀, 𝟙 α₀⟩)) x, by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  pullback_chart c d F := M.pullback_chart c d F
  maximal c d U _ φ _ hφ :=
    comp_eq_of_functionFieldPullback (R := .of (AddMonoidAlgebra ℤ (X.ψ.obj α₀).Λ)) U.ι
      (M.chart d) φ (M.chart c)
      fun F => (congrArg U.ι.functionFieldPullback.hom
        ((latticeTorus.functionFieldEquiv _).eq_symm_apply.2 (M.pullback_chart c d F))).trans
          (hφ _).symm

end AlgebraicGeometry.PositiveSpace

namespace MonomialGluing

open ClusterEnsemble LatticeSeed

def IsMono {H₁ H₂ : PositiveTorus.Birational} (φ : H₁ ⟶ H₂) : Prop :=
  ∃ e : (H₂ : PositiveTorus).Λ ≃+ (H₁ : PositiveTorus).Λ,
    φ.pullback = latticeTorus.monomialPullback e

theorem monomialPullback_refl {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] :
    latticeTorus.monomialPullback (AddEquiv.refl Λ) = RingEquiv.refl _ := by
  rw [latticeTorus.monomialPullback]
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.refl Λ)).toRingEquiv = RingEquiv.refl _ := by
    rw [AddMonoidAlgebra.domCongr_refl]
    rfl
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]

theorem monomialPullback_trans {Λ₁ Λ₂ Λ₃ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
    [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [AddCommGroup Λ₃] [Module.Free ℤ Λ₃]
    (e₂ : Λ₃ ≃+ Λ₂) (e₁ : Λ₂ ≃+ Λ₁) :
    (latticeTorus.monomialPullback e₂).trans (latticeTorus.monomialPullback e₁) =
      latticeTorus.monomialPullback (e₂.trans e₁) := by
  rw [latticeTorus.monomialPullback, latticeTorus.monomialPullback,
    latticeTorus.monomialPullback, ← IsFractionRing.ringEquivOfRingEquiv_comp]
  congr 1
  ext x : 1
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | single v a =>
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, AddMonoidAlgebra.domCongr_single,
      AddEquiv.trans_apply]

theorem isMono_id (H : PositiveTorus.Birational) : IsMono (𝟙 H) :=
  ⟨AddEquiv.refl _, monomialPullback_refl.symm⟩

theorem isMono_comp {H₁ H₂ H₃ : PositiveTorus.Birational} {φ : H₁ ⟶ H₂} {ψ : H₂ ⟶ H₃}
    (hφ : IsMono φ) (hψ : IsMono ψ) : IsMono (φ ≫ ψ) := by
  obtain ⟨e₁, h₁⟩ := hφ
  obtain ⟨e₂, h₂⟩ := hψ
  refine ⟨e₂.trans e₁, ?_⟩
  change ψ.pullback.trans φ.pullback = _
  rw [h₁, h₂, monomialPullback_trans]

theorem isMono_inv {H₁ H₂ : PositiveTorus.Birational} {φ : H₁ ⟶ H₂} (hφ : IsMono φ) :
    IsMono (Groupoid.inv φ) := by
  obtain ⟨e, h⟩ := hφ
  refine ⟨e.symm, ?_⟩
  change φ.pullback.symm = _
  rw [h]
  rfl

variable {Λ : Type} [AddCommGroup Λ]

theorem xMutationIso_rankOne (t : LatticeSeed (Fin 1) Λ) (k : Fin 1) (hk : k ∉ t.frozen) :
    t.xMutationIso k hk = PositiveTorus.monomialIso (H₁ := t.xPositive)
      (H₂ := (t.mutate k hk).xPositive) (AddEquiv.refl _) := by
  apply PositiveBirationalIso.ext_character
  intro v
  refine (xMutationIso_pullback_single t k hk v).trans ?_
  have hf : (fun i : Fin 1 => if i = k then (0 : ℤ) else -⌊t.toSeed.ε i k⌋) = 0 := by
    funext i; rw [if_pos (Subsingleton.elim i k)]; rfl
  rw [hf, map_zero]
  erw [LinearMap.zero_apply, zpow_zero, mul_one]
  change _ = latticeTorus.monomialPullback (AddEquiv.refl _) _
  rw [monomialPullback_refl]
  rfl

theorem isMono_xStep {s t : LatticeSeed (Fin 1) Λ} (e : s.ClusterStep t) :
    IsMono (xStep.map e) := by
  cases e with
  | mutate k hk =>
    refine ⟨AddEquiv.refl _, ?_⟩
    change (s.xMutationIso k hk).pullback = _
    rw [xMutationIso_rankOne]
    rfl
  | iso f => exact ⟨_, rfl⟩

theorem isMono_path {a b : Paths (Quiver.Symmetrify (LatticeSeed (Fin 1) Λ))} (p : a ⟶ b) :
    IsMono ((Paths.lift (Quiver.Symmetrify.lift (xStep (I := Fin 1) (Λ := Λ)))).map p) := by
  induction p with
  | nil => exact isMono_id _
  | cons p e ih =>
    erw [Paths.lift_cons]
    refine isMono_comp ih ?_
    rcases e with e | e
    · exact isMono_xStep e
    · exact isMono_inv (isMono_xStep e)

theorem isMono_xFree {x y : Quiver.FreeGroupoid (LatticeSeed (Fin 1) Λ)} (g : x ⟶ y) :
    IsMono (xFree.map g) := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
  exact isMono_path p

theorem isMono_xPositiveSpace (s : LatticeSeed (Fin 1) Λ) {α β : (xPositiveSpace s).G}
    (f : α ⟶ β) : IsMono ((xPositiveSpace s).ψ.map f) := by
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor TrivialHomRel).map_surjective f.hom
  show IsMono ((CategoryTheory.Quotient.lift TrivialHomRel xFree
    (fun _ _ _ _ h => xFree_respects _ _ _ _ h)).map f.hom)
  rw [← hg]
  exact isMono_xFree g

end MonomialGluing

namespace ClusterEnsemble.LatticeSeed

open MonomialGluing

variable {Λ : Type} [AddCommGroup Λ]

def xMonomialTransitionsOfRankOne (s : LatticeSeed (Fin 1) Λ) :
    (xPositiveSpace s).MonomialTransitions ⟨⟨⟨s⟩⟩, rfl⟩ where
  equiv c := Classical.choose (isMono_xPositiveSpace s c.2)
  pullback_eq c := Classical.choose_spec (isMono_xPositiveSpace s c.2)

def xClusterSchemeOfRankOne (s : LatticeSeed (Fin 1) Λ) :
    (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  (xMonomialTransitionsOfRankOne s).gluedScheme

end ClusterEnsemble.LatticeSeed
