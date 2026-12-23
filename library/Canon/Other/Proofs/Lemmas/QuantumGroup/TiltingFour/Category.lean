import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.NegligibleQuotient
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.UnitGenerated.Vect
import Canon.Other.Proofs.Lemmas.LinearAlgebra.AnticommutingTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Extension
import Canon.Other.Proofs.Lemmas.QuantumGroup.TiltingFour.Duality
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylPivotTrace

/-!
# Tilting modules at a fourth root of unity and their negligible morphisms

At `ζ² = -1`, whenever the tilting modules of `sl₂` are closed under tensor products and duals,
they form an additive spherical category, and its quotient by the negligible morphisms is tensor
equivalent to the category of finite-dimensional vector spaces.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.CartanDatum (typeA)

namespace Canon.LusztigSpecialisation.FourthRoot

universe u

variable {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

variable (ζ) in
/-- The finite-dimensional modules of quantum `sl₂` at `ζ`. -/
abbrev Modules := FinDimModule k (LusztigSpecialisation (typeA 1) ζ)

local instance : PivotalCategory (Modules ζ) :=
  FinDimModule.pivotalCategory
    (isPivotalElement_pivotalElement (CartanDatum.TypeA.isFiniteType (m := 1)))

lemma pivotalElement_eq : pivotalElement (typeA 1) ζ = kGen ζ := by
  rw [pivotalElement, kGen, CartanDatum.twoRho, CartanDatum.positiveRoots_A1, finsum_mem_singleton]

/-- `catTrace` is `LinearMap.trace` twisted by `K`. -/
lemma catTrace_apply {X : Modules ζ} (f : X ⟶ X) :
    ((catTrace f).hom.hom.hom (1 : k) : k) =
      LinearMap.trace k X (Algebra.lsmul k k X (kGen ζ) * f.hom.hom.hom) := by
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.toFGModuleCat
    (f.hom ≫ FGModuleCat.ofHom (X.action (pivotalElement (typeA 1) ζ)))).trans ?_
  rw [pivotalElement_eq]
  rfl

/-- `rightCatTrace` is `LinearMap.trace` twisted by `K⁻¹`. -/
lemma rightCatTrace_apply {X : Modules ζ} (f : X ⟶ X) :
    ((rightCatTrace f).hom.hom.hom (1 : k) : k) =
      LinearMap.trace k X (Algebra.lsmul k k X (kInv ζ) * f.hom.hom.hom) := by
  have hg := isPivotalElement_pivotalElement (ζ := ζ) (CartanDatum.TypeA.isFiniteType (m := 1))
  let e : X.toFGModuleCat ≅ X.toFGModuleCat :=
    (LinearEquiv.ofBijective (X.action (pivotalElement (typeA 1) ζ))
      ((Module.End.isUnit_iff _).1 (hg.isGroupLikeElem.isUnit.map X.action))).toFGModuleCatIso
  have he : e.inv = FGModuleCat.ofHom (X.action (kInv ζ)) := by
    refine e.inv_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    show X.action (kInv ζ) (X.action (pivotalElement (typeA 1) ζ) x) = x
    rw [← Module.End.mul_apply, ← map_mul, pivotalElement_eq, kInv_mul_kGen, map_one]
    rfl
  refine Eq.trans ?_ ((FGModuleCatPivotal.rightCatTrace_eq_trace k X.toFGModuleCat
    (e.inv ≫ f.hom)).trans ?_)
  · rfl
  · rw [he, LinearMap.trace_mul_comm k _ f.hom.hom.hom]; rfl

lemma hom_smul {X Y : Modules ζ} (f : X ⟶ Y) (a : LusztigSpecialisation (typeA 1) ζ) (x : X) :
    f.hom.hom.hom (a • x) = a • f.hom.hom.hom x :=
  FinDimModule.comm_apply f a x

/-- The underlying linear map of a morphism. -/
def underlyingMap (X Y : Modules ζ) : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) where
  toFun f := f.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma underlyingMap_injective (X Y : Modules ζ) : Function.Injective (underlyingMap X Y) :=
  fun _ _ h => FinDimModule.hom_ext (FGModuleCat.hom_ext h)

instance (X Y : Modules ζ) : FiniteDimensional k (X ⟶ Y) :=
  Module.Finite.of_injective (underlyingMap X Y) (underlyingMap_injective X Y)

/-- An invariant vector as a morphism out of the unit. -/
def vectorHom {X : Modules ζ} {v : X} (hv : v ∈ invariantVectors X) : 𝟙_ (Modules ζ) ⟶ X :=
  ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k X v), fun a => LinearMap.ext fun (c : k) => by
    show (Coalgebra.counit (R := k) a * c) • v = a • c • v
    rw [smul_comm a c, hv a, smul_smul, mul_comm]⟩

/-- An invariant functional as a morphism to the unit. -/
def functionalHom {X : Modules ζ} {b : Module.Dual k X} (hb : b ∈ invariantFunctionals ζ X) :
    X ⟶ 𝟙_ (Modules ζ) :=
  ⟨FGModuleCat.ofHom b, fun a => LinearMap.ext fun x => hb a x⟩

variable (hζ : (ζ : k) ^ 2 = -1)
include hζ

section Object

variable {X : Modules ζ} (hX : IsTypeOne (typeA 1) ζ X) (hW : HasWeylFiltration (typeA 1) ζ X)
  (hX' : IsTypeOne (typeA 1) ζ (FinDimModule.dualModule X))
  (hW' : HasWeylFiltration (typeA 1) ζ (FinDimModule.dualModule X))
include hX hW hX' hW'

/-- Both traces of an endomorphism agree. -/
lemma trace_kGen_eq (f : X ⟶ X) :
    LinearMap.trace k X (Algebra.lsmul k k X (kGen ζ) * f.hom.hom.hom) =
      LinearMap.trace k X (Algebra.lsmul k k X (kInv ζ) * f.hom.hom.hom) := by
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← map_sub]
  refine LinearMap.trace_eq_zero_of_anticommute (E := Algebra.lsmul k k X (raising ζ))
    (by rw [← map_mul, raising_mul_raising hζ, map_zero])
    (LinearMap.ext fun x => ?_) fun x hx => ?_
  · show raising ζ • (kGen ζ - kInv ζ) • f.hom.hom.hom x =
      -((kGen ζ - kInv ζ) • f.hom.hom.hom (raising ζ • x))
    rw [hom_smul, ← mul_smul, ← mul_smul, ← neg_smul, mul_sub, sub_mul, kGen_mul_raising hζ,
      kInv_mul_raising hζ, neg_sub_neg, neg_sub]
  · obtain ⟨w, hw, -, y, hy⟩ := exists_raising_eq_sub_weightZero hζ hX hW hX' hW'
      (v := f.hom.hom.hom x) (by rw [← hom_smul, show raising ζ • x = 0 from hx, map_zero])
    refine ⟨-((kGen ζ - kInv ζ) • y), ?_⟩
    show raising ζ • -((kGen ζ - kInv ζ) • y) = (kGen ζ - kInv ζ) • f.hom.hom.hom x
    have h1 : kGen ζ • w = w := by
      rw [kGen, (mem_weightSpace.1 hw).1 0]
      simp
    have h2 : kInv ζ • w = w := by
      conv_lhs => rw [← h1, ← mul_smul, kInv_mul_kGen, one_smul]
    have e : raising ζ * (kGen ζ - kInv ζ) = -((kGen ζ - kInv ζ) * raising ζ) := by
      rw [mul_sub, sub_mul, kGen_mul_raising hζ, kInv_mul_raising hζ, neg_sub_neg, neg_sub]
    rw [smul_neg, ← mul_smul, e, neg_smul, neg_neg, mul_smul, hy, smul_sub, sub_smul _ _ w, h1, h2,
      sub_self, sub_zero]

/-- The identity is a sum of morphisms through the unit, up to a morphism all of whose traces
vanish. -/
lemma exists_through_unit :
    ∃ (m : ℕ) (f : Fin m → (X ⟶ 𝟙_ (Modules ζ))) (g : Fin m → (𝟙_ (Modules ζ) ⟶ X)),
      ∀ h : X ⟶ X, catTrace (h ≫ (𝟙 X - ∑ i, f i ≫ g i)) = 0 := by
  obtain ⟨m, a, b, ha, hb, hab⟩ := exists_invariant_combination hζ hX hW hX' hW'
  refine ⟨m, fun i => functionalHom (hb i), fun i => vectorHom (ha i), fun h => ?_⟩
  refine FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
  rw [catTrace_apply]
  show _ = (0 : k)
  let P : X ⟶ X := 𝟙 X - ∑ i, functionalHom (hb i) ≫ vectorHom (ha i)
  have hP : ∀ x, P.hom.hom.hom x = x - ∑ i, b i x • a i := fun x => by
    show underlyingMap X X P x = _
    rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
    rfl
  refine LinearMap.trace_eq_zero_of_anticommute (E := Algebra.lsmul k k X (raising ζ))
    (by rw [← map_mul, raising_mul_raising hζ, map_zero])
    (LinearMap.ext fun x => ?_) fun x hx => ?_
  · show raising ζ • kGen ζ • (h ≫ P).hom.hom.hom x =
      -(kGen ζ • (h ≫ P).hom.hom.hom (raising ζ • x))
    rw [hom_smul, ← mul_smul, ← mul_smul, ← neg_smul, kGen_mul_raising hζ, neg_neg]
  · obtain ⟨y, hy⟩ := hab (h.hom.hom.hom x)
      (by rw [← hom_smul, show raising ζ • x = 0 from hx, map_zero])
    refine ⟨-(kGen ζ • y), ?_⟩
    show raising ζ • -(kGen ζ • y) = kGen ζ • P.hom.hom.hom (h.hom.hom.hom x)
    rw [hP, ← hy, ← mul_smul, smul_neg, ← mul_smul, kGen_mul_raising hζ, neg_smul]

end Object

omit hζ in
/-- A sum of copies of the unit among the tilting modules. -/
lemma exists_sum_units (n : ℕ) :
    ∃ (W : Modules ζ) (ι : Fin n → (𝟙_ (Modules ζ) ⟶ W)) (π : Fin n → (W ⟶ 𝟙_ (Modules ζ))),
      tiltingModules (typeA 1) ζ W ∧
        (∀ i j, ι i ≫ π j = if i = j then 𝟙 _ else 0) ∧ ∑ i, π i ≫ ι i = 𝟙 W := by
  induction n with
  | zero =>
    let W : (Modules ζ) := FinDimModule.of k (LusztigSpecialisation (typeA 1) ζ) PUnit.{u + 1}
    have hW : Subsingleton W := inferInstanceAs (Subsingleton PUnit.{u + 1})
    have h : ∀ S T : Submodule (LusztigSpecialisation (typeA 1) ζ) W, S = T := fun _ _ =>
      Subsingleton.elim _ _
    refine ⟨W, Fin.elim0, Fin.elim0, ⟨Subsingleton.elim _ _,
      ⟨0, fun _ => ⊥, rfl, h _ _, fun j => j.elim0⟩, ⟨0, fun _ => ⊥, rfl, h _ _, fun j => j.elim0⟩⟩,
      fun i => i.elim0, FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨W, ι, π, hW, hιπ, hid⟩ := ih
    let U : Type u := (𝟙_ (Modules ζ) : Modules ζ)
    let Y : (Modules ζ) := FinDimModule.of k (LusztigSpecialisation (typeA 1) ζ) (U × W)
    let inl : 𝟙_ (Modules ζ) ⟶ Y :=
      ⟨FGModuleCat.ofHom (LinearMap.inl k U W), fun a => LinearMap.ext fun x =>
        show ((a • x, (0 : W)) : U × W) = a • (x, (0 : W)) by rw [Prod.smul_mk, smul_zero]⟩
    let inr : W ⟶ Y :=
      ⟨FGModuleCat.ofHom (LinearMap.inr k U W), fun a => LinearMap.ext fun x =>
        show (((0 : U), a • x) : U × W) = a • ((0 : U), x) by rw [Prod.smul_mk, smul_zero]⟩
    let fst : Y ⟶ 𝟙_ (Modules ζ) :=
      ⟨FGModuleCat.ofHom (LinearMap.fst k U W), fun _ => LinearMap.ext fun _ => rfl⟩
    let snd : Y ⟶ W :=
      ⟨FGModuleCat.ofHom (LinearMap.snd k U W), fun _ => LinearMap.ext fun _ => rfl⟩
    refine ⟨Y, Fin.cons inl fun i => ι i ≫ inr, Fin.cons fst fun i => snd ≫ π i,
      ⟨?_, (tiltingModules_unit (D := typeA 1) (ζ := ζ)).2.prod hW.2⟩, fun i j => ?_, ?_⟩
    · show ⨆ μ, weightSpace (typeA 1) ζ (U × W) μ = ⊤
      refine top_le_iff.mp ?_
      rw [← LinearMap.sup_range_inl_inr, LinearMap.range_eq_map, LinearMap.range_eq_map,
        ← (show ⨆ μ, weightSpace (typeA 1) ζ (𝟙_ (Modules ζ) : Modules ζ) μ = ⊤ from
          (tiltingModules_unit (D := typeA 1) (ζ := ζ)).1), Submodule.map_iSup,
        ← (show ⨆ μ, weightSpace (typeA 1) ζ W μ = ⊤ from hW.1), Submodule.map_iSup]
      refine sup_le (iSup_mono fun μ => ?_) (iSup_mono fun μ => ?_) <;>
      · rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, mem_weightSpace] at hv
        simp [mem_weightSpace, hv.1, hv.2]
    · have h₁ : inl ≫ fst = 𝟙 _ := rfl
      have h₂ : inl ≫ snd = 0 := rfl
      have h₃ : inr ≫ fst = 0 := rfl
      have h₄ : inr ≫ snd = 𝟙 _ := rfl
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · simp [h₁]
      · simp [← Category.assoc, h₂, (Fin.succ_ne_zero j).symm]
      · simp [h₃, Fin.succ_ne_zero i]
      · simp [Category.assoc, reassoc_of% h₄, hιπ]
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, hid, Category.id_comp]
      exact FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun ⟨x, y⟩ =>
        show (((x : U), (0 : W)) : U × W) + ((0 : U), y) = (x, y) by simp))

section Subcategory

variable [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]

variable (ζ) in
/-- The tilting modules of quantum `sl₂` at `ζ`. -/
abbrev Tilting := (tiltingModules (typeA 1) ζ).FullSubcategory

local instance : RightRigidCategory (Tilting ζ) := DualClosed.rightRigidCategory _

local instance : PivotalCategory (Tilting ζ) := DualClosed.pivotalCategory _

/-- The tilting modules form an additive spherical category. -/
theorem isAdditiveSpherical : IsAdditiveSpherical k (Tilting ζ) where
  trace_eq {X} f := ObjectProperty.hom_ext _ <|
    FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring (by
      have hX' := IsClosedUnderRightDuals.prop_rightDual _ X.property
      exact ((catTrace_apply f.hom).trans (trace_kGen_eq hζ X.property.1 X.property.2.1
        hX'.1 hX'.2.1 f.hom)).trans (rightCatTrace_apply f.hom).symm)))
  finiteDimensional X Y :=
    Module.Finite.of_injective
      ({ toFun := fun f => f.hom, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (X ⟶ Y) →ₗ[k] (X.obj ⟶ Y.obj))
      fun _ _ h => ObjectProperty.hom_ext _ h
  unit_bijective := by
    have e : ∀ c : k, ((c • 𝟙 (𝟙_ (Tilting ζ))).hom.hom.hom.hom (1 : k) : k) = c :=
      fun c => mul_one c
    refine ⟨fun c d h => (e c).symm.trans ((congrArg (fun f => (f.hom.hom.hom.hom (1 : k) : k))
      h).trans (e d)), fun f => ⟨(f.hom.hom.hom.hom (1 : k) : k), ?_⟩⟩
    exact ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring
      (e _))))

variable [IsAdditiveSpherical k (Tilting ζ)]

/-- The quotient by the negligible morphisms is tensor equivalent to vector spaces. -/
theorem tensorEquivalent_negligibleQuotient :
    TensorEquivalent k (NegligibleQuotient (Tilting ζ)) (FGModuleCat.{u} k) := by
  have : ∀ X : NegligibleQuotient (Tilting ζ), Module.Finite k
      (𝟙_ (NegligibleQuotient (Tilting ζ)) ⟶ X) :=
    fun X =>
    have := IsAdditiveSpherical.finiteDimensional (k := k) (𝟙_ (Tilting ζ)) X.as
    Module.Finite.of_surjective
      ((NegligibleQuotient.functor (Tilting ζ)).mapLinearMap k (X := 𝟙_ (Tilting ζ)))
      (NegligibleQuotient.functor (Tilting ζ)).map_surjective
  have hu : Function.Bijective fun c : k => c • 𝟙 (𝟙_ (NegligibleQuotient (Tilting ζ))) := by
    refine ⟨fun c d h => sub_eq_zero.1 ?_, fun f => ?_⟩
    · have h' := (NegligibleQuotient.map_eq_map_iff (c • 𝟙 (𝟙_ (Tilting ζ)))
        (d • 𝟙 (𝟙_ (Tilting ζ)))).1 h (𝟙 _)
      have h'' := congrArg (fun φ => (φ.hom.hom.hom.hom (1 : k) : k)) h'
      rw [Category.id_comp, ← sub_smul] at h''
      refine ((?_ : _ = c - d).symm.trans h'').trans rfl
      refine (catTrace_apply _).trans ?_
      have hK : Coalgebra.counit (R := k) (kGen ζ) = 1 := by
        rw [← pivotalElement_eq]
        exact (isPivotalElement_pivotalElement
          (CartanDatum.TypeA.isFiniteType (m := 1))).isGroupLikeElem.counit_eq_one
      rw [show (Algebra.lsmul k k _ (kGen ζ) * ((c - d) • 𝟙 (𝟙_ (Tilting ζ))).hom.hom.hom.hom :
          Module.End k k) = (c - d) • (1 : Module.End k k) from LinearMap.ext fun (x : k) => by
        show Coalgebra.counit (R := k) (kGen ζ) * ((c - d) * x) = (c - d) * x
        rw [hK, one_mul], map_smul, LinearMap.trace_one]
      show (c - d) * ((Module.finrank k k : ℕ) : k) = _
      rw [Module.finrank_self, Nat.cast_one, mul_one]
    · obtain ⟨f', rfl⟩ := (NegligibleQuotient.functor (Tilting ζ)).map_surjective f
      obtain ⟨c, rfl⟩ := (IsAdditiveSpherical.unit_bijective (k := k) (C := (Tilting ζ))).2 f'
      exact ⟨c, rfl⟩
  refine tensorEquivalent_fgModuleCat hu (fun X => ?_) fun n => ?_
  · obtain ⟨⟨X, hX⟩⟩ := X
    have hX' := IsClosedUnderRightDuals.prop_rightDual _ hX
    obtain ⟨m, f, g, hfg⟩ := exists_through_unit hζ hX.1 hX.2.1 hX'.1 hX'.2.1
    let F : Fin m → ((⟨X, hX⟩ : Tilting ζ) ⟶ 𝟙_ (Tilting ζ)) := fun i => ObjectProperty.homMk (f i)
    let G : Fin m → (𝟙_ (Tilting ζ) ⟶ ⟨X, hX⟩) := fun i => ObjectProperty.homMk (g i)
    refine ⟨m, fun i => (NegligibleQuotient.functor (Tilting ζ)).map (F i),
      fun i => (NegligibleQuotient.functor (Tilting ζ)).map (G i), ?_⟩
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum]
    refine ((NegligibleQuotient.map_eq_map_iff _ _).2 fun h => ?_).symm
    refine ObjectProperty.hom_ext _ ((congrArg catTrace ?_).trans (hfg h.hom))
    have e : (∑ i, F i ≫ G i).hom = ∑ i, f i ≫ g i :=
      ((tiltingModules (typeA 1) ζ).ι.map_sum _ _).trans rfl
    show h.hom ≫ (𝟙 X - (∑ i, F i ≫ G i).hom) = _
    rw [e]
  · obtain ⟨W, ι, π, hW, hιπ, hid⟩ := exists_sum_units (ζ := ζ) n
    let A : Fin n → (𝟙_ (Tilting ζ) ⟶ ⟨W, hW⟩) := fun i => ObjectProperty.homMk (ι i)
    let B : Fin n → ((⟨W, hW⟩ : Tilting ζ) ⟶ 𝟙_ (Tilting ζ)) := fun i => ObjectProperty.homMk (π i)
    refine ⟨(NegligibleQuotient.functor (Tilting ζ)).obj ⟨W, hW⟩,
      fun i => (NegligibleQuotient.functor (Tilting ζ)).map (A i),
      fun i => (NegligibleQuotient.functor (Tilting ζ)).map (B i), fun i j => ?_, ?_⟩
    · rw [← Functor.map_comp, show A i ≫ B j =
          (if i = j then (1 : k) else 0) • 𝟙 (𝟙_ (Tilting ζ)) from
        ObjectProperty.hom_ext _ ((hιπ i j).trans (by
          split_ifs
          · rw [one_smul]; rfl
          · rw [zero_smul]; rfl))]
      rfl
    · simp only [← Functor.map_comp]
      rw [← Functor.map_sum]
      refine congrArg (NegligibleQuotient.functor (Tilting ζ)).map (ObjectProperty.hom_ext _ ?_)
      exact (((tiltingModules (typeA 1) ζ).ι.map_sum _ _).trans rfl).trans hid

end Subcategory

end Canon.LusztigSpecialisation.FourthRoot

end
