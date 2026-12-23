import Canon.Skein.Cluster.FockGoncharov.Tropical
import Canon.Skein.Cluster.FockGoncharov.Tropical.Sanity


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace QT.Witnesses.Skein.Cluster.FockGoncharov.Tropical

instance isFractionRing_latticeTorus (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    IsFractionRing (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ Λ))

section Lattice

variable {Λ₁ Λ₂ Λ₃ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [AddCommGroup Λ₃]
  [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] [Module.Free ℤ Λ₃]

omit [Module.Free ℤ Λ₁] in
theorem le_comap_nonZeroDivisors {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ) :
    nonZeroDivisors (AddMonoidAlgebra ℚ Λ₁) ≤
      (nonZeroDivisors (AddMonoidAlgebra ℚ Λ₂)).comap (AddMonoidAlgebra.mapDomainRingHom ℚ φ) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (AddMonoidAlgebra.mapDomain_injective hφ)

def latticePullback (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ) :
    (torusScheme ℚ Λ₁).functionField →+* (torusScheme ℚ Λ₂).functionField :=
  IsLocalization.map _ (AddMonoidAlgebra.mapDomainRingHom ℚ φ) (le_comap_nonZeroDivisors hφ)

theorem latticePullback_algebraMap (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ)
    (a : AddMonoidAlgebra ℚ Λ₁) :
    latticePullback φ hφ (algebraMap _ _ a) =
      algebraMap _ _ (AddMonoidAlgebra.mapDomainRingHom ℚ φ a) :=
  IsLocalization.map_eq _ _

theorem latticePullback_congr {φ ψ : Λ₁ →+ Λ₂} (e : φ = ψ) (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) (x : (torusScheme ℚ Λ₁).functionField) :
    latticePullback φ hφ x = latticePullback ψ hψ x := by
  subst e
  rfl

theorem latticePullback_id (x : (torusScheme ℚ Λ₁).functionField) :
    latticePullback (AddMonoidHom.id Λ₁) Function.injective_id x = x :=
  RingHom.congr_fun (IsLocalization.map_unique _ (RingHom.id _) fun a => by simp) x

theorem latticePullback_comp (φ : Λ₁ →+ Λ₂) (hφ : Function.Injective φ) (χ : Λ₂ →+ Λ₃)
    (hχ : Function.Injective χ) (x : (torusScheme ℚ Λ₁).functionField) :
    latticePullback χ hχ (latticePullback φ hφ x) = latticePullback (χ.comp φ) (hχ.comp hφ) x := by
  unfold latticePullback
  rw [IsLocalization.map_map]
  have key : ∀ (g : AddMonoidAlgebra ℚ Λ₁ →+* AddMonoidAlgebra ℚ Λ₃)
      (hg : nonZeroDivisors _ ≤ (nonZeroDivisors _).comap g),
      g = AddMonoidAlgebra.mapDomainRingHom ℚ (χ.comp φ) →
      IsLocalization.map (torusScheme ℚ Λ₃).functionField g hg x =
        IsLocalization.map (torusScheme ℚ Λ₃).functionField
          (AddMonoidAlgebra.mapDomainRingHom ℚ (χ.comp φ)) (le_comap_nonZeroDivisors (hχ.comp hφ))
          x := by
    rintro g hg rfl
    rfl
  exact key _ _ (AddMonoidAlgebra.mapDomainRingHom_comp χ φ).symm

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem coeff_mapDomain_nonneg {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ)
    (a : AddMonoidAlgebra ℚ Λ₁) (ha : ∀ v, 0 ≤ a.coeff v) (w : Λ₂) :
    0 ≤ (AddMonoidAlgebra.mapDomainRingHom ℚ φ a).coeff w := by
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  by_cases hw : w ∈ Set.range φ
  · obtain ⟨v, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply hφ]
    exact ha v
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]

theorem mapsTo_latticePullback {φ : Λ₁ →+ Λ₂} (hφ : Function.Injective φ) :
    Set.MapsTo (latticePullback φ hφ) (latticeTorus.positiveRationalFunctions Λ₁)
      (latticeTorus.positiveRationalFunctions Λ₂) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom ℚ φ) :=
    AddMonoidAlgebra.mapDomain_injective hφ
  refine ⟨_, _, hinj.ne ha |>.trans_eq (map_zero _), hinj.ne hb |>.trans_eq (map_zero _),
    coeff_mapDomain_nonneg hφ a ha', coeff_mapDomain_nonneg hφ b hb', ?_⟩
  rw [← latticePullback_algebraMap φ hφ, ← latticePullback_algebraMap φ hφ, ← map_mul, h]

end Lattice

def coordinateInclusion {m n : ℕ} (h : m ≤ n) : (Fin m →₀ ℤ) →+ (Fin n →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (Fin.castLE h)

theorem coordinateInclusion_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (coordinateInclusion h) :=
  Finsupp.mapDomain_injective (Fin.castLE_injective h)

theorem coordinateInclusion_refl (n : ℕ) :
    coordinateInclusion (le_refl n) = AddMonoidHom.id _ := by
  ext x
  simp [coordinateInclusion, Fin.castLE_rfl]

theorem coordinateInclusion_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    coordinateInclusion (h₁.trans h₂) = (coordinateInclusion h₂).comp (coordinateInclusion h₁) := by
  ext x
  simp only [coordinateInclusion, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    ← Finsupp.mapDomain_comp]
  rfl

def coordinateProjection {m n : ℕ} (h : m ≤ n) :
    PositiveTorus.standard n ⟶ PositiveTorus.standard m :=
  show PositiveMap _ _ from
  { pullback := fun f => ⟨latticePullback (coordinateInclusion h)
      (coordinateInclusion_injective h) f, mapsTo_latticePullback _ f.2⟩
    map_add' := fun _ _ _ e => by simp only [e, map_add]
    map_mul' := fun _ _ _ e => by simp only [e, map_mul] }

theorem coordinateProjection_refl (n : ℕ) : coordinateProjection (le_refl n) = 𝟙 _ := by
  refine PositiveMap.ext (funext fun f => Subtype.ext ?_)
  change latticePullback _ _ f.1 = f.1
  exact (latticePullback_congr (coordinateInclusion_refl n) _ Function.injective_id _).trans
    (latticePullback_id f.1)

theorem coordinateProjection_trans {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    coordinateProjection (h₁.trans h₂) = coordinateProjection h₂ ≫ coordinateProjection h₁ := by
  refine PositiveMap.ext (funext fun f => Subtype.ext ?_)
  change latticePullback _ _ f.1 = latticePullback _ _ (latticePullback _ _ f.1)
  rw [latticePullback_comp]
  exact latticePullback_congr (coordinateInclusion_trans h₁ h₂) _ _ _

abbrev torusSpace (n : ℕ) : PositiveSpace.{0} :=
  PositiveSpace.tautological (Discrete PUnit.{1}) (PositiveTorus.standard n)

def torusRestriction {m n : ℕ} (h : m ≤ n) :
    (torusSpace n).ψ ⋙ PositiveTorus.Birational.toPos ⟶
      𝟭 (torusSpace n).G ⋙ (torusSpace m).ψ ⋙ PositiveTorus.Birational.toPos where
  app _ := coordinateProjection h
  naturality _ _ _ := rfl

def torusTower : GeneralizedPositiveSpace.{0} where
  ι := ℕ
  nonempty := ⟨0⟩
  space := torusSpace
  isThin := fun _ (a b : Discrete PUnit.{1}) => Discrete.instSubsingletonDiscreteHom a b
  restrictionFunctor := fun _ => 𝟭 _
  restriction := torusRestriction
  restrictionFunctor_refl := fun _ => rfl
  restrictionFunctor_trans := fun _ _ => rfl
  restriction_refl := fun n _ => by
    rw [eqToHom_refl]
    exact coordinateProjection_refl n
  restriction_trans := fun h₁ h₂ _ => by
    rw [eqToHom_refl, Category.comp_id]
    exact coordinateProjection_trans h₁ h₂

end QT.Witnesses.Skein.Cluster.FockGoncharov.Tropical
