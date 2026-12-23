import Canon.AlgebraicGeometry.IndCoh.KoszulDuality
import Canon.AlgebraicGeometry.IndCoh.KoszulDuality.Sanity

open CategoryTheory TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.KoszulDuality

open ExteriorAlgebra.DGModule

/-- The free DG module `Λ(ℚ) = ℚ ⊕ ℚε` over `Sym(ǧ*[1]) = Λ(ℚ¹)`: `1 = (0, 1)` in degree `0`,
`ε = (1, 0)` in degree `-1`, zero differential, the generator acting by `1 ↦ ε`, `ε ↦ 0`.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def freeModel : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) (ℚ × ℚ) where
  grade n := if n = 0 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else
    if n = -1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else ⊥
  isInternal := ComplementaryLemmas.isInternal_pair LinearMap.isCompl_range_inl_inr.symm
  act := ExteriorAlgebra.lift ℚ ⟨LinearMap.toSpanSingleton ℚ _
      (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) ∘ₗ LinearMap.proj 0,
    fun w => LinearMap.ext fun x => by simp⟩
  d := 0
  d_comp_d := by simp
  d_grade n := by simp
  act_grade w n := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : n = 0
    · subst h0; obtain ⟨c, rfl⟩ := hx; simp
    · by_cases h1 : n = -1
      · subst h1; simp only [show (-1 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at hx
        obtain ⟨c, rfl⟩ := hx; simp
      · simp only [h0, h1, ↓reduceIte, SetLike.mem_coe, Submodule.mem_bot] at hx
        subst hx; split_ifs <;> simp
  d_act w := by simp

/-- The augmentation `Λ(ℚ) → 0 = ℚ`, `(a, b) ↦ b` (killing `ε`): a degree-`0` `Λ`-linear chain
map from the free module to the augmentation module.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def augMap : freeModel.Hom (augmentation (R := ℚ) (W := Fin 1 → ℚ)) where
  toLinearMap := LinearMap.snd ℚ ℚ ℚ
  map_grade n := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : n = 0
    · subst h0; simp [augmentation]
    · by_cases h1 : n = -1
      · subst h1
        simp only [freeModel, show (-1 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at hx
        obtain ⟨c, rfl⟩ := hx; simp
      · simp only [freeModel, h0, h1, ↓reduceIte, SetLike.mem_coe, Submodule.mem_bot] at hx
        subst hx; simp
  comp_d := by simp [freeModel, augmentation]
  comp_act a := by
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
        Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.smul_comp,
        LinearMap.id_comp, LinearMap.comp_id]
    | ι w =>
      exact LinearMap.ext fun x => by
        simp [freeModel, augmentation, ExteriorAlgebra.algebraMapInv]
    | mul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
    | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- `augMap` is not zero: it sends `1` to `1`. -/
theorem augMap_one : augMap.toLinearMap ((0 : ℚ), (1 : ℚ)) = 1 := rfl

/-- `End(0) = Sym(ǧ[-2])` for `ǧ = ℚ²`: the Koszul dual `Hom_{Λ(ℚ²)}(0, 0)` of the augmentation
module, `Sym((ℚ²)^*) ⊗ ℚ` with the generators in degree `2` and zero differential.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def endAugmentation :
    SymmetricAlgebra.DGModule ℚ (Module.Dual ℚ (Fin 2 → ℚ))
      (SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 2 → ℚ)) ⊗[ℚ] ℚ) :=
  (augmentation (R := ℚ) (W := Fin 2 → ℚ)).koszulDual (Pi.basisFun ℚ (Fin 2))

/-- The generators of `End(0)` sit in degree `2`. -/
theorem endAugmentation_gen_mem (φ : Module.Dual ℚ (Fin 2 → ℚ)) :
    SymmetricAlgebra.ι ℚ _ φ ⊗ₜ[ℚ] (1 : ℚ) ∈ endAugmentation.grade 2 :=
  koszulDual_augmentation_gen_mem _ φ

/-- The Koszul dual of the augmentation `Λ(ℚ) → 0`: the `Sym(ǧ[-2])`-linear chain map
`Sym((ℚ¹)^*) ⊗ Λ(ℚ) → Sym((ℚ¹)^*) ⊗ ℚ = End(0)`, `s ⊗ (a, b) ↦ s ⊗ b`, from the Koszul complex.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def koszulMap :
    (freeModel.koszulDual (Pi.basisFun ℚ (Fin 1))).Hom
      ((augmentation (R := ℚ) (W := Fin 1 → ℚ)).koszulDual (Pi.basisFun ℚ (Fin 1))) :=
  koszulDualMap _ augMap

/-- `koszulMap` is not zero: `1 ⊗ 1 ↦ 1 ⊗ 1`. -/
theorem koszulMap_one :
    koszulMap.toLinearMap (1 ⊗ₜ ((0 : ℚ), (1 : ℚ))) = (1 ⊗ₜ (1 : ℚ)) := rfl

/-- A DG `Λ(ℚ¹)`-module, bundled: an object of `IndCoh(G_{pt/V})` for `V = 𝔸¹`
(chain level). -/
structure DGLambdaMod where
  /-- The underlying `ℚ`-module. -/
  carrier : ModuleCat.{0} ℚ
  /-- The DG `Λ(ℚ¹)`-module structure. -/
  dg : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) carrier

/-- Morphisms of DG `Λ`-modules agree when their underlying maps do. -/
theorem dgHom_ext {A B : DGLambdaMod} {f g : A.dg.Hom B.dg}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

/-- DG `Λ(ℚ¹)`-modules with degree-`0` `Λ`-linear chain maps. -/
instance : Category DGLambdaMod where
  Hom A B := A.dg.Hom B.dg
  id A := Hom.id A.dg
  comp f g := Hom.comp g f
  id_comp _ := dgHom_ext (LinearMap.comp_id _)
  comp_id _ := dgHom_ext (LinearMap.id_comp _)
  assoc _ _ _ := dgHom_ext (LinearMap.comp_assoc _ _ _).symm

/-- The underlying `ℚ`-module of a DG `Λ(ℚ¹)`-module. -/
noncomputable def forgetDG : DGLambdaMod ⥤ ModuleCat.{0} ℚ where
  obj A := A.carrier
  map f := ModuleCat.ofHom (show Hom _ _ from f).toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `i_{z,V}^!` for `U = pt`, `V = 𝔸¹ = ℚ¹`, `Z = pt ×_V pt = G_{pt/V}` and `z` the point: here
`i_{z,V} = id`, so `i_{z,V}^!` sends a DG `Λ(ℚ¹)`-module (an object of `IndCoh(G_{pt/V})`, taken
at chain level) to itself and a chain map to itself.
Catalogue: rt-con-functor-i-z-v-factorization-i-z-i-z-v-pt. -/
noncomputable def identityRestriction :
    AlgebraicGeometry.QuasiSmooth.RelativePointRestriction (0 : Fin 1 → MvPolynomial Empty ℚ) :=
  ⟨isEmptyElim, 0, fun _ => by simp⟩

/-- `i_{z,V}^!` for `identityRestriction` sends a DG module to itself: `m ↦ 1 ⊗ m` is bijective and
keeps the differential, the action and degrees. -/
theorem identityRestriction_restrict {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (MvPolynomial Empty ℚ) M] [IsScalarTower ℚ (MvPolynomial Empty ℚ) M]
    (A : ComplementaryLemmas.KoszulModule (Fintype.linearCombination (MvPolynomial Empty ℚ)
      (0 : Fin 1 → MvPolynomial Empty ℚ)) M) :
    Function.Bijective (fun m : M => (1 : ExteriorAlgebra ℚ (Empty → ℚ)) ⊗ₜ[ℚ] m) ∧
      (∀ m, (A.restrict identityRestriction).d (1 ⊗ₜ m) = 1 ⊗ₜ A.d m) ∧
      (∀ (w : Fin 1 → ℚ) m, (A.restrict identityRestriction).act (ExteriorAlgebra.ι ℚ w) (1 ⊗ₜ m) =
        1 ⊗ₜ A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) m) ∧
      ∀ n, ∀ m ∈ A.grade n, 1 ⊗ₜ m ∈ (A.restrict identityRestriction).grade n :=
  A.restrict_of_isEmpty identityRestriction

/-- `m ↦ 1 ⊗ m`, the identification of `M` with its restriction along the identity. -/
noncomputable def pointUnit (M : Type) [AddCommGroup M] [Module ℚ M] :
    M →ₗ[ℚ] ExteriorAlgebra ℚ (Empty → ℚ) ⊗[ℚ] M :=
  TensorProduct.mk ℚ (ExteriorAlgebra ℚ (Empty → ℚ)) M 1

/-- A DG `Λ(ℚ¹)`-module `P` regarded as a Koszul module over the coordinate ring
`MvPolynomial Empty ℚ` of the point, with the same differential, action and degrees. -/
structure KoszulLift {M : Type} [AddCommGroup M] [Module ℚ M]
    (P : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M) where
  /-- The action of the coordinate ring of the point. -/
  [polyModule : Module (MvPolynomial Empty ℚ) M]
  /-- It extends the action of `ℚ`. -/
  [tower : IsScalarTower ℚ (MvPolynomial Empty ℚ) M]
  /-- The Koszul module. -/
  koszul : ComplementaryLemmas.KoszulModule (Fintype.linearCombination (MvPolynomial Empty ℚ)
    (0 : Fin 1 → MvPolynomial Empty ℚ)) M
  /-- The differentials agree. -/
  d_eq : ∀ m : M, koszul.d m = P.d m
  /-- The actions agree. -/
  act_eq : ∀ (w : Fin 1 → ℚ) (m : M),
    koszul.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) m =
      P.act (ExteriorAlgebra.ι ℚ w) m
  /-- The degrees agree. -/
  mem_grade : ∀ n, ∀ m ∈ P.grade n, m ∈ koszul.grade n

section IdentityRestriction

variable {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M} {Q : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) N}

/-- Morphisms commute with the differentials, on elements. -/
theorem hom_d (f : P.Hom Q) (m : M) : f.toLinearMap (P.d m) = Q.d (f.toLinearMap m) := by
  first
    | exact LinearMap.congr_fun f.comp_d m
    | exact (LinearMap.congr_fun f.comp_d m).symm

/-- Morphisms commute with the generators, on elements. -/
theorem hom_act (f : P.Hom Q) (w : Fin 1 → ℚ) (m : M) :
    f.toLinearMap (P.act (ExteriorAlgebra.ι ℚ w) m) =
      Q.act (ExteriorAlgebra.ι ℚ w) (f.toLinearMap m) :=
  LinearMap.congr_fun (f.comp_act (ExteriorAlgebra.ι ℚ w)) m

/-- A map commuting with the generators is `Λ`-linear. -/
theorem comp_act_of_ι (f : M →ₗ[ℚ] N)
    (h : ∀ (w : Fin 1 → ℚ) (m : M), f (P.act (ExteriorAlgebra.ι ℚ w) m) =
      Q.act (ExteriorAlgebra.ι ℚ w) (f m)) (a : ExteriorAlgebra ℚ (Fin 1 → ℚ)) :
    f ∘ₗ P.act a = Q.act a ∘ₗ f := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
      Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.id_comp, LinearMap.comp_id]
  | ι w => exact LinearMap.ext fun m => h w m
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- An injective morphism reflects degrees. -/
theorem mem_grade_of_map (f : P.Hom Q) (hf : Function.Injective f.toLinearMap) {n : ℤ} {m : M}
    (hm : f.toLinearMap m ∈ Q.grade n) : m ∈ P.grade n := by
  have hP := P.isInternal
  have hQ := Q.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hP hQ
  have hmt : m ∈ iSup P.grade := by
    rw [hP.2]
    exact Submodule.mem_top
  have hle : iSup P.grade ≤ P.grade n ⊔ ⨆ (j : ℤ) (_ : j ≠ n), P.grade j := by
    refine iSup_le fun j => ?_
    by_cases h : j = n
    · subst h
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hmt)
  have hfa : f.toLinearMap a ∈ Q.grade n := f.map_grade n (Submodule.mem_map_of_mem ha)
  have hfb : f.toLinearMap b ∈ Q.grade n := by
    have h := sub_mem hm hfa
    rwa [map_add, add_sub_cancel_left] at h
  have hfb' : f.toLinearMap b ∈ ⨆ (j : ℤ) (_ : j ≠ n), Q.grade j := by
    have : (⨆ (j : ℤ) (_ : j ≠ n), P.grade j).map f.toLinearMap ≤
        ⨆ (j : ℤ) (_ : j ≠ n), Q.grade j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => f.map_grade j
    exact this (Submodule.mem_map_of_mem hb)
  have h0 : f.toLinearMap b = 0 :=
    Submodule.disjoint_def.1 (iSupIndep_def.1 hQ.1 n) _ hfb hfb'
  have hb0 : b = 0 := hf (h0.trans (map_zero _).symm)
  rw [hb0, add_zero]
  exact ha

/-- `i_{z,V}^! P` for `identityRestriction`. -/
noncomputable def KoszulLift.restrict (A : KoszulLift P) :
    ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) (ExteriorAlgebra ℚ (Empty → ℚ) ⊗[ℚ] M) :=
  letI := A.polyModule
  haveI := A.tower
  A.koszul.restrict identityRestriction

/-- `m ↦ 1 ⊗ m` is bijective. -/
theorem KoszulLift.unit_bijective (A : KoszulLift P) : Function.Bijective (pointUnit M) :=
  (@identityRestriction_restrict M _ _ A.polyModule A.tower A.koszul).1

/-- `m ↦ 1 ⊗ m` keeps the differential. -/
theorem KoszulLift.restrict_d (A : KoszulLift P) (m : M) :
    A.restrict.d (pointUnit M m) = pointUnit M (P.d m) := by
  have h := (@identityRestriction_restrict M _ _ A.polyModule A.tower A.koszul).2.1 m
  rw [← A.d_eq m]
  exact h

/-- `m ↦ 1 ⊗ m` keeps the action. -/
theorem KoszulLift.restrict_act (A : KoszulLift P) (w : Fin 1 → ℚ) (m : M) :
    A.restrict.act (ExteriorAlgebra.ι ℚ w) (pointUnit M m) =
      pointUnit M (P.act (ExteriorAlgebra.ι ℚ w) m) := by
  have h := (@identityRestriction_restrict M _ _ A.polyModule A.tower A.koszul).2.2.1 w m
  rw [← A.act_eq w m]
  exact h

/-- `m ↦ 1 ⊗ m` keeps degrees. -/
theorem KoszulLift.restrict_grade (A : KoszulLift P) (n : ℤ) (m : M) (hm : m ∈ P.grade n) :
    pointUnit M m ∈ A.restrict.grade n :=
  (@identityRestriction_restrict M _ _ A.polyModule A.tower A.koszul).2.2.2 n m
    (A.mem_grade n m hm)

/-- `m ↦ 1 ⊗ m` as a morphism `P → i_{z,V}^! P` of DG `Λ(ℚ¹)`-modules. -/
noncomputable def KoszulLift.unit (A : KoszulLift P) : P.Hom A.restrict where
  toLinearMap := pointUnit M
  map_grade n := by
    rintro _ ⟨m, hm, rfl⟩
    exact A.restrict_grade n m hm
  comp_d := by
    refine LinearMap.ext fun m => ?_
    first
      | exact (A.restrict_d m).symm
      | exact A.restrict_d m
  comp_act a := comp_act_of_ι (pointUnit M) (fun w m => (A.restrict_act w m).symm) a

/-- `id ⊗ f` sends `1 ⊗ m` to `1 ⊗ f m`. -/
theorem lTensor_pointUnit (f : M →ₗ[ℚ] N) (m : M) :
    f.lTensor (ExteriorAlgebra ℚ (Empty → ℚ)) (pointUnit M m) = pointUnit N (f m) := rfl

/-- `i_{z,V}^!` for `identityRestriction` on morphisms: `f ↦ id ⊗ f`. -/
noncomputable def KoszulLift.restrictMap (A : KoszulLift P) (B : KoszulLift Q) (f : P.Hom Q) :
    A.restrict.Hom B.restrict where
  toLinearMap := f.toLinearMap.lTensor (ExteriorAlgebra ℚ (Empty → ℚ))
  map_grade n := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, rfl⟩ := A.unit_bijective.2 x
    have hm : m ∈ P.grade n := mem_grade_of_map A.unit A.unit_bijective.1 hx
    have hfm : f.toLinearMap m ∈ Q.grade n := f.map_grade n (Submodule.mem_map_of_mem hm)
    have h := B.restrict_grade n (f.toLinearMap m) hfm
    exact h
  comp_d := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨m, rfl⟩ := A.unit_bijective.2 x
    have key : f.toLinearMap.lTensor (ExteriorAlgebra ℚ (Empty → ℚ))
        (A.restrict.d (pointUnit M m)) = B.restrict.d (pointUnit N (f.toLinearMap m)) := by
      rw [A.restrict_d, lTensor_pointUnit, B.restrict_d, hom_d]
    first
      | exact key
      | exact key.symm
  comp_act a := comp_act_of_ι (f.toLinearMap.lTensor (ExteriorAlgebra ℚ (Empty → ℚ)))
    (fun w x => by
      obtain ⟨m, rfl⟩ := A.unit_bijective.2 x
      have key : f.toLinearMap.lTensor (ExteriorAlgebra ℚ (Empty → ℚ))
          (A.restrict.act (ExteriorAlgebra.ι ℚ w) (pointUnit M m)) =
            B.restrict.act (ExteriorAlgebra.ι ℚ w) (pointUnit N (f.toLinearMap m)) := by
        rw [A.restrict_act, lTensor_pointUnit, B.restrict_act, hom_act]
      exact key) a

/-- The Koszul dual of `f` is `s ⊗ m ↦ s ⊗ f m`. -/
theorem koszulDualMap_pure (f : P.Hom Q)
    (s : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 1 → ℚ))) (m : M) :
    (koszulDualMap (Pi.basisFun ℚ (Fin 1)) f).toLinearMap (s ⊗ₜ[ℚ] m) =
      s ⊗ₜ[ℚ] f.toLinearMap m := rfl

/-- Koszul duality keeps commutative squares. -/
theorem koszulDualMap_square {M' N' : Type} [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N']
    [Module ℚ N'] {P' : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M'}
    {Q' : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) N'}
    (f : P.Hom Q) (f' : P'.Hom Q') (e : P.Hom P') (e' : Q.Hom Q')
    (h : ∀ m, f'.toLinearMap (e.toLinearMap m) = e'.toLinearMap (f.toLinearMap m))
    (x : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 1 → ℚ)) ⊗[ℚ] M) :
    (koszulDualMap (Pi.basisFun ℚ (Fin 1)) f').toLinearMap
        ((koszulDualMap (Pi.basisFun ℚ (Fin 1)) e).toLinearMap x) =
      (koszulDualMap (Pi.basisFun ℚ (Fin 1)) e').toLinearMap
        ((koszulDualMap (Pi.basisFun ℚ (Fin 1)) f).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s m =>
    rw [koszulDualMap_pure, koszulDualMap_pure, koszulDualMap_pure, koszulDualMap_pure, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end IdentityRestriction

/-- `identityRestriction` followed by Koszul duality sends `augMap` to `koszulMap`, under the
identifications `m ↦ 1 ⊗ m` of the modules with their restrictions. -/
theorem identityRestriction_koszulFiberMap (A : KoszulLift freeModel)
    (B : KoszulLift (augmentation (R := ℚ) (W := Fin 1 → ℚ)))
    (x : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 1 → ℚ)) ⊗[ℚ] (ℚ × ℚ)) :
    (koszulDualMap (Pi.basisFun ℚ (Fin 1)) (A.restrictMap B augMap)).toLinearMap
        ((koszulDualMap (Pi.basisFun ℚ (Fin 1)) A.unit).toLinearMap x) =
      (koszulDualMap (Pi.basisFun ℚ (Fin 1)) B.unit).toLinearMap (koszulMap.toLinearMap x) :=
  koszulDualMap_square augMap (A.restrictMap B augMap) A.unit B.unit (fun _ => rfl) x

/-- `ℚ² → ℚ¹`, the second coordinate (the coordinate of `V` normal to `U`). -/
noncomputable def secondCoord : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun _ => 1)

/-- A grading `(Mₙ × M_{n-1})ₙ` of `M × M` is internal when `(Mₙ)ₙ` is. -/
theorem isInternal_prod {M : Type} [AddCommGroup M] [Module ℚ M] {g : ℤ → Submodule ℚ M}
    (h : DirectSum.IsInternal g) :
    DirectSum.IsInternal (fun n : ℤ => (g n).prod (g (n - 1))) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  obtain ⟨hI, hT⟩ := h
  refine ⟨iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hx hx' => ?_, ?_⟩
  · rw [Submodule.mem_prod] at hx
    have h1 : x.1 ∈ ⨆ (j : ℤ) (_ : j ≠ n), g j := by
      have : (⨆ (j : ℤ) (_ : j ≠ n), (g j).prod (g (j - 1))).map (LinearMap.fst ℚ M M) ≤
          ⨆ (j : ℤ) (_ : j ≠ n), g j := by
        rw [Submodule.map_iSup]
        refine iSup_mono fun j => ?_
        rw [Submodule.map_iSup]
        refine iSup_mono fun _ => ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (Submodule.mem_prod.1 hy).1
      exact this ⟨x, hx', rfl⟩
    have h2 : x.2 ∈ ⨆ (j : ℤ) (_ : j ≠ n - 1), g j := by
      have : (⨆ (j : ℤ) (_ : j ≠ n), (g j).prod (g (j - 1))).map (LinearMap.snd ℚ M M) ≤
          ⨆ (j : ℤ) (_ : j ≠ n - 1), g j := by
        rw [Submodule.map_iSup]
        refine iSup_le fun j => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hj => ?_
        rintro _ ⟨y, hy, rfl⟩
        exact Submodule.mem_iSup_of_mem (j - 1)
          (Submodule.mem_iSup_of_mem (by omega) (Submodule.mem_prod.1 hy).2)
      exact this ⟨x, hx', rfl⟩
    exact Prod.ext (Submodule.disjoint_def.1 (iSupIndep_def.1 hI n) _ hx.1 h1)
      (Submodule.disjoint_def.1 (iSupIndep_def.1 hI (n - 1)) _ hx.2 h2)
  · refine eq_top_iff.2 fun x _ => ?_
    have h1 : (x.1, (0 : M)) ∈ ⨆ n, (g n).prod (g (n - 1)) := by
      have hx : x.1 ∈ ⨆ n, g n := hT ▸ Submodule.mem_top
      have : (⨆ n, g n).map (LinearMap.inl ℚ M M) ≤ ⨆ n, (g n).prod (g (n - 1)) := by
        rw [Submodule.map_iSup]
        refine iSup_mono fun n => ?_
        rintro _ ⟨y, hy, rfl⟩
        exact Submodule.mem_prod.2 ⟨hy, by simp⟩
      exact this ⟨x.1, hx, rfl⟩
    have h2 : ((0 : M), x.2) ∈ ⨆ n, (g n).prod (g (n - 1)) := by
      have hx : x.2 ∈ ⨆ n, g n := hT ▸ Submodule.mem_top
      have : (⨆ n, g n).map (LinearMap.inr ℚ M M) ≤ ⨆ n, (g n).prod (g (n - 1)) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun n => ?_
        rintro _ ⟨y, hy, rfl⟩
        exact Submodule.mem_iSup_of_mem (n + 1) (Submodule.mem_prod.2 ⟨by simp, by simpa using hy⟩)
      exact this ⟨x.2, hx, rfl⟩
    simpa using add_mem h1 h2

section HomDG

variable {M : Type} [AddCommGroup M] [Module ℚ M] (A : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M)

/-- `w ∈ ℚ²` acting on `Hom_{Λ(ℚ¹)}(Λ(ℚ²), M) = M × M`:
`(m, m') ↦ (w₀ m' + e_{w₁} m, -e_{w₁} m')`. -/
noncomputable def homAct : (Fin 2 → ℚ) →ₗ[ℚ] Module.End ℚ (M × M) where
  toFun w := LinearMap.prod
    (w 0 • LinearMap.snd ℚ M M + A.act (ExteriorAlgebra.ι ℚ (secondCoord w)) ∘ₗ LinearMap.fst ℚ M M)
    (-(A.act (ExteriorAlgebra.ι ℚ (secondCoord w)) ∘ₗ LinearMap.snd ℚ M M))
  map_add' w w' := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [add_smul] <;> abel
  map_smul' c w := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [mul_smul, smul_add]

/-- `homAct` squares to zero. -/
theorem homAct_sq (w : Fin 2 → ℚ) : homAct A w * homAct A w = 0 := by
  have hsq (m : M) : A.act (ExteriorAlgebra.ι ℚ (secondCoord w))
      (A.act (ExteriorAlgebra.ι ℚ (secondCoord w)) m) = 0 := by
    simpa only [map_mul, map_zero, Module.End.mul_apply, LinearMap.zero_apply] using
      congrArg (fun a => A.act a m) (ExteriorAlgebra.ι_sq_zero (R := ℚ) (secondCoord w))
  refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [homAct, hsq]

/-- `i_{z,V}^! M = Hom_{Λ(ℚ¹)}(Λ(ℚ²), M) = M × M` as a DG `Λ(ℚ²)`-module: `(m, m')` in
degree `n` for `m ∈ Mₙ`, `m' ∈ M_{n-1}`, differential `(m, m') ↦ (dm, -dm')`. -/
noncomputable def homDG : ExteriorAlgebra.DGModule ℚ (Fin 2 → ℚ) (M × M) where
  grade n := (A.grade n).prod (A.grade (n - 1))
  isInternal := isInternal_prod A.isInternal
  act := ExteriorAlgebra.lift ℚ ⟨homAct A, homAct_sq A⟩
  d := A.d.prodMap (-A.d)
  d_comp_d := by
    have hdd (m : M) : A.d (A.d m) = 0 := by
      simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun A.d_comp_d m
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [hdd]
  d_grade n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod] at hx
    rw [Submodule.mem_prod]
    have h2 := A.d_grade (n - 1) (Submodule.mem_map_of_mem hx.2)
    rw [sub_add_cancel] at h2
    exact ⟨A.d_grade n (Submodule.mem_map_of_mem hx.1), by simpa using h2⟩
  act_grade w n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod] at hx
    rw [Submodule.mem_prod]
    have h1 := A.act_grade (secondCoord w) n (Submodule.mem_map_of_mem hx.1)
    have h2 := A.act_grade (secondCoord w) (n - 1) (Submodule.mem_map_of_mem hx.2)
    simp only [ExteriorAlgebra.lift_ι_apply, homAct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.prod_apply]
    exact ⟨add_mem (Submodule.smul_mem _ _ hx.2) h1, neg_mem h2⟩
  d_act w := by
    have hda (v : Fin 1 → ℚ) (m : M) : A.d (A.act (ExteriorAlgebra.ι ℚ v) m) =
        -A.act (ExteriorAlgebra.ι ℚ v) (A.d m) := by
      simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] using
        LinearMap.congr_fun (A.d_act v) m
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> (simp [homAct, hda]; try abel)

end HomDG

/-- `i_{z,V}^!` on morphisms: `f ↦ Hom(Λ(ℚ²), f) = f × f`. -/
noncomputable def homMap {M M' : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup M']
    [Module ℚ M'] {A : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M}
    {A' : ExteriorAlgebra.DGModule ℚ (Fin 1 → ℚ) M'} (f : A.Hom A') :
    (homDG A).Hom (homDG A') where
  toLinearMap := f.toLinearMap.prodMap f.toLinearMap
  map_grade n := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (A.grade n).prod (A.grade (n - 1)) at hx
    change _ ∈ (A'.grade n).prod (A'.grade (n - 1))
    rw [Submodule.mem_prod] at hx ⊢
    exact ⟨f.map_grade n (Submodule.mem_map_of_mem hx.1),
      f.map_grade (n - 1) (Submodule.mem_map_of_mem hx.2)⟩
  comp_d := by
    have hd (m : M) := LinearMap.congr_fun f.comp_d m
    simp only [LinearMap.comp_apply] at hd
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [homDG, hd]
  comp_act a := by
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
        Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul, LinearMap.smul_comp,
        LinearMap.id_comp, LinearMap.comp_id]
    | ι w =>
      have ha (v : Fin 1 → ℚ) (m : M) :=
        LinearMap.congr_fun (f.comp_act (ExteriorAlgebra.ι ℚ v)) m
      simp only [LinearMap.comp_apply] at ha
      refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [homDG, homAct, ha]
    | mul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
    | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- The underlying `ℚ`-module `M × M` of `i_{z,V}^! M`. -/
noncomputable def homFunctor : DGLambdaMod ⥤ ModuleCat.{0} ℚ where
  obj A := ModuleCat.of ℚ (A.carrier × A.carrier)
  map f := ModuleCat.ofHom (homMap (show Hom _ _ from f)).toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A DG `Λ(ℚ²)`-module, bundled: an object of `IndCoh(G_{pt/V})` for `V = 𝔸²`
(chain level). -/
structure DGLambdaMod2 where
  /-- The underlying `ℚ`-module. -/
  carrier : ModuleCat.{0} ℚ
  /-- The DG `Λ(ℚ²)`-module structure. -/
  dg : ExteriorAlgebra.DGModule ℚ (Fin 2 → ℚ) carrier

/-- Morphisms of DG `Λ(ℚ²)`-modules agree when their underlying maps do. -/
theorem dgHom_ext2 {A B : DGLambdaMod2} {f g : A.dg.Hom B.dg}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

/-- DG `Λ(ℚ²)`-modules with degree-`0` `Λ`-linear chain maps. -/
instance : Category DGLambdaMod2 where
  Hom A B := A.dg.Hom B.dg
  id A := Hom.id A.dg
  comp f g := Hom.comp g f
  id_comp _ := dgHom_ext2 (LinearMap.comp_id _)
  comp_id _ := dgHom_ext2 (LinearMap.id_comp _)
  assoc _ _ _ := dgHom_ext2 (LinearMap.comp_assoc _ _ _).symm

/-- `i_{z,V}^! : IndCoh(Z) → IndCoh(G_{pt/V})` for `U = 𝔸¹ ↪ V = 𝔸²`, `t ↦ (t, 0)`, `z = 0`:
`Z = U ×_V pt = G_{pt/𝔸¹}`, `IndCoh(Z)` = DG `Λ(ℚ¹)`-modules (chain level), and
`i_{z,V}^! M = Hom_{Λ(ℚ¹)}(Λ(ℚ²), M)` (`Λ(ℚ²)` finite free over `Λ(ℚ¹)`).
Catalogue: rt-con-functor-i-z-v-factorization-i-z-i-z-v-pt. -/
noncomputable def homRestriction : DGLambdaMod ⥤ DGLambdaMod2 where
  obj A := ⟨ModuleCat.of ℚ (A.carrier × A.carrier), homDG A.dg⟩
  map {A B} f := (homMap (show A.dg.Hom B.dg from f) :)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free rank-one DG module over `Sym(ǧ*[1]) = Λ(ℚ²)` (`ǧ = ℚ²`), in degrees `-1, …, 1`:
`i_{z,V}^! 𝒪_Z = Hom_{Λ(ℚ¹)}(Λ(ℚ²), Λ(ℚ¹)) ≅ Λ(ℚ²)[1]` (`Λ(ℚ¹)` is self-dual), carrier
`(ℚ × ℚ) × (ℚ × ℚ)`.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def freeModel2 : ExteriorAlgebra.DGModule ℚ (Fin 2 → ℚ) ((ℚ × ℚ) × (ℚ × ℚ)) :=
  homDG freeModel

/-- The top form `e₀ e₁` of `Λ(ℚ²)` acts nontrivially on `freeModel2`: it is free of rank one
(`dim = 4 = dim Λ(ℚ²)`). -/
theorem freeModel2_top :
    freeModel2.act (ExteriorAlgebra.ι ℚ (Pi.single 0 1) * ExteriorAlgebra.ι ℚ (Pi.single 1 1))
      (((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (1 : ℚ))) = (((-1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))) := by
  simp [freeModel2, homDG, homAct, secondCoord, freeModel]
  rfl

/-- The dual `Hom_{Λ(ℚ¹)}(Λ(ℚ²), ℚ) = i_{z,V}^! 0` of `Λ(ℚ²)/(e₁)`, a DG `Λ(ℚ²)`-module on `ℚ²`. -/
noncomputable def augModel2 : ExteriorAlgebra.DGModule ℚ (Fin 2 → ℚ) (ℚ × ℚ) :=
  homDG augmentation

/-- The Koszul dual of `i_{z,V}^!` of the augmentation `Λ(ℚ¹) → 0`: the `Sym(ǧ[-2])`-linear chain
map `Sym((ℚ²)^*) ⊗ Λ(ℚ²)[1] → Sym((ℚ²)^*) ⊗ ℚ²`, `s ⊗ ((a, b), (a', b')) ↦ s ⊗ (b, b')`, between
Koszul complexes for `ǧ = ℚ²`.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def koszulMap2 :
    (freeModel2.koszulDual (Pi.basisFun ℚ (Fin 2))).Hom
      (augModel2.koszulDual (Pi.basisFun ℚ (Fin 2))) :=
  koszulDualMap _ (homMap augMap)

/-- `koszulMap2` is not zero: `1 ⊗ ((0, 1), (0, 0)) ↦ 1 ⊗ (1, 0)`. -/
theorem koszulMap2_one :
    koszulMap2.toLinearMap (1 ⊗ₜ (((0 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ)))) =
      (1 ⊗ₜ ((1 : ℚ), (0 : ℚ))) := rfl

/-- `homRestriction` followed by Koszul duality sends `augMap` to `koszulMap2`. -/
theorem homRestriction_koszulFiberMap :
    (koszulDualMap _ (show freeModel2.Hom augModel2 from (homRestriction.map
      (show (⟨ModuleCat.of ℚ (ℚ × ℚ), freeModel⟩ : DGLambdaMod) ⟶ ⟨ModuleCat.of ℚ ℚ, augmentation⟩
        from augMap) :)) :
      (freeModel2.koszulDual (Pi.basisFun ℚ (Fin 2))).Hom
        (augModel2.koszulDual (Pi.basisFun ℚ (Fin 2)))).toLinearMap = koszulMap2.toLinearMap := rfl

end RT.Witnesses.AlgebraicGeometry.IndCoh.KoszulDuality

