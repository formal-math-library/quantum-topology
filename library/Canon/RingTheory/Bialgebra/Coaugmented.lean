import Canon.RingTheory.Bialgebra.CommMon
import Canon.AlgebraicTopology.LoopSpace.GroupCompletion
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Ideal.Cotangent

open CategoryTheory Coalgebra TensorProduct

universe u v w x

variable (R : Type u) [CommRing R]

/-- The category `CoAlg^aug_k` of coaugmented coalgebras: cocommutative `k`-coalgebras `C` with a
coalgebra map `k → C` (a coaugmentation), i.e. the under-category `(CoAlg_k)_{k/}` at the trivial
coalgebra `k`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 1.1.22.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.2.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definition 2.2.
Catalogue: ht-def-coaugmented-coalgebra. -/
abbrev CoaugCocommCoalgCat : Type _ :=
  Under (⟨CoalgCat.of R R, inferInstanceAs (IsCocomm R R)⟩ : CocommCoalgCat.{u, u} R)

/-- The forgetful functor `BiAlg_k → CoAlg^aug_k`: a bialgebra `H` regarded as a coalgebra
coaugmented by its unit `k → H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.26.
Catalogue: ht-con-forgetful-functor-from-bialgebras-to-coaugmented-coalgebras. -/
noncomputable def CommCocommBialgCat.toCoaugCocommCoalgCat :
    CommCocommBialgCat.{u} R ⥤ CoaugCocommCoalgCat R :=
  Functor.toUnder
    ({ obj := fun H => ⟨CoalgCat.of R H.obj, H.property⟩
       map := fun φ => ObjectProperty.homMk (CoalgCat.ofHom φ.hom.hom.toCoalgHom)
       map_id := fun _ => rfl
       map_comp := fun _ _ => rfl } : CommCocommBialgCat.{u} R ⥤ CocommCoalgCat.{u, u} R) _
    (fun H => ObjectProperty.homMk (CoalgCat.ofHom (Bialgebra.unitBialgHom R H.obj).toCoalgHom))
    (fun φ => by
      apply ObjectProperty.hom_ext; apply CoalgCat.hom_ext; ext
      exact AlgHomClass.commutes φ.hom.hom _)

namespace Coalgebra

variable {R} {C D : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]

variable (R C) in
/-- The augmentation submodule `C₀ = ker(ε_C : C → k)` of a coaugmented coalgebra `C`; with the
coaugmentation `x`, `C ≃ k ⊕ C₀` by `c ↦ (ε c, c - ε(c) x)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.24.
Catalogue: ht-def-augmentation-submodule-of-a-coaugmented-coalgebra. -/
def augmentationSubmodule : Submodule R C := LinearMap.ker (counit : C →ₗ[R] R)

/-- The relations of the smash product `C ∧ D` of coalgebras coaugmented by `u` and `w`, with
points `x = u 1`, `y = w 1`: `c ⊗ y - ε(c) (x ⊗ y)` and `x ⊗ d - ε(d) (x ⊗ y)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
def smashRelations (u : R →ₗc[R] C) (w : R →ₗc[R] D) : Submodule R (C ⊗[R] D) :=
  Submodule.span R (Set.range (fun c : C => c ⊗ₜ w 1 - counit (R := R) c • (u 1 ⊗ₜ[R] w 1)) ∪
    Set.range (fun d : D => u 1 ⊗ₜ d - counit (R := R) d • (u 1 ⊗ₜ[R] w 1)))

/-- The relations of `C ∧ D` span a coideal, so `C ∧ D` is a coalgebra.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
instance (u : R →ₗc[R] C) (w : R →ₗc[R] D) : (smashRelations u w).IsCoideal := by
  obtain ⟨I, hI⟩ : ∃ I, smashRelations u w = I := ⟨_, rfl⟩
  rw [hI]
  have hu := IsGroupLikeElem.map u ((isGroupLikeElem_self (R := R)).2 rfl)
  have hw := IsGroupLikeElem.map w ((isGroupLikeElem_self (R := R)).2 rfl)
  obtain ⟨z, hz⟩ : ∃ z, Submodule.Quotient.mk (p := I) (u 1 ⊗ₜ w 1) = z := ⟨_, rfl⟩
  have hrel : ∀ t ∈ I, Submodule.Quotient.mk (p := I) t = 0 := fun t ht =>
    (Submodule.Quotient.mk_eq_zero I).2 ht
  have hC : ∀ c : C, Submodule.Quotient.mk (p := I) (c ⊗ₜ w 1) = counit (R := R) c • z :=
    fun c => by
      rw [← hz, ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
      exact hrel _ (hI ▸ Submodule.subset_span (.inl ⟨c, rfl⟩))
  have hD : ∀ d : D, Submodule.Quotient.mk (p := I) (u 1 ⊗ₜ d) = counit (R := R) d • z :=
    fun d => by
      rw [← hz, ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
      exact hrel _ (hI ▸ Submodule.subset_span (.inr ⟨d, rfl⟩))
  have hE : ∀ {E : Type v} [AddCommGroup E] [Module R E] [Coalgebra R E] (e : E),
      map (LinearMap.toSpanSingleton R _ z ∘ₗ counit) (LinearMap.toSpanSingleton R _ z ∘ₗ counit)
        (comul e) = counit (R := R) e • (z ⊗ₜ[R] z) := by
    intro E _ _ _ e
    rw [TensorProduct.map_comp, LinearMap.comp_apply, ← LinearMap.lTensor_comp_rTensor
      (f := (counit : E →ₗ[R] R)) (g := (counit : E →ₗ[R] R)), LinearMap.comp_apply,
      rTensor_counit_comul]
    simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul,
        LinearMap.toSpanSingleton_apply, one_smul, tmul_smul]
  have hCC : ∀ s : C ⊗[R] C, map I.mkQ I.mkQ (AlgebraTensorModule.tensorTensorTensorComm R R R R
      C C D D (s ⊗ₜ (w 1 ⊗ₜ w 1))) = map (LinearMap.toSpanSingleton R _ z ∘ₗ counit)
        (LinearMap.toSpanSingleton R _ z ∘ₗ counit) s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | tmul a b => simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul,
        _root_.TensorProduct.map_tmul, Submodule.mkQ_apply, hC, tmul_smul, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.toSpanSingleton_apply]
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
  have hDD : ∀ s : D ⊗[R] D, map I.mkQ I.mkQ (AlgebraTensorModule.tensorTensorTensorComm R R R R
      C C D D ((u 1 ⊗ₜ u 1) ⊗ₜ s)) = map (LinearMap.toSpanSingleton R _ z ∘ₗ counit)
        (LinearMap.toSpanSingleton R _ z ∘ₗ counit) s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | tmul a b => simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul,
        _root_.TensorProduct.map_tmul, Submodule.mkQ_apply, hD, tmul_smul, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.toSpanSingleton_apply]
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  have key : ∀ t ∈ I, counit (R := R) t = 0 ∧ map I.mkQ I.mkQ (comul t) = 0 := by
    intro t ht
    rw [← hI, smashRelations] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨c, rfl⟩ | ⟨d, rfl⟩
      · refine ⟨by simp only [map_sub, counit_tmul, hw.counit_eq_one, smul_eq_mul, one_mul,
          map_smul, hu.counit_eq_one, mul_one, sub_self], ?_⟩
        rw [map_sub, map_smul, TensorProduct.comul_tmul, TensorProduct.comul_tmul,
          hw.comul_eq_tmul_self, hu.comul_eq_tmul_self, map_sub, map_smul, hCC (comul c),
          hCC (u 1 ⊗ₜ u 1), hE]
        simp only [_root_.TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
            hu.counit_eq_one, LinearMap.toSpanSingleton_apply, one_smul, sub_self]
      · refine ⟨by simp only [map_sub, counit_tmul, hu.counit_eq_one, smul_eq_mul, mul_one,
          map_smul, hw.counit_eq_one, sub_self], ?_⟩
        rw [map_sub, map_smul, TensorProduct.comul_tmul, TensorProduct.comul_tmul,
          hw.comul_eq_tmul_self, hu.comul_eq_tmul_self, map_sub, map_smul, hDD (comul d),
          hDD (w 1 ⊗ₜ w 1), hE]
        simp only [_root_.TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
            hw.counit_eq_one, LinearMap.toSpanSingleton_apply, one_smul, sub_self]
    | zero => simp only [map_zero, and_self]
    | add a b _ _ ha hb => simp only [map_add, ha.1, hb.1, add_zero, ha.2, hb.2, and_self]
    | smul r a _ ha => simp only [map_smul, ha.1, smul_eq_mul, mul_zero, ha.2, smul_zero, and_self]
  exact ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2⟩

/-- The smash product `C ∧ D` of coalgebras coaugmented by `u` and `w`: `C ⊗ D` with the two maps
`C → C ⊗ D ← D` (through `y`, `x`) identified with those through the coaugmentation `[x ⊗ y]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
abbrev SmashProduct (u : R →ₗc[R] C) (w : R →ₗc[R] D) : Type v := C ⊗[R] D ⧸ smashRelations u w

namespace SmashProduct

/-- The coaugmentation `k → C ∧ D`, `1 ↦ [x ⊗ y]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
noncomputable def coaugmentation (u : R →ₗc[R] C) (w : R →ₗc[R] D) :
    R →ₗc[R] SmashProduct u w :=
  (Quotient.mkQCoalgHom _).comp ((Coalgebra.TensorProduct.map u w).comp
    (Coalgebra.TensorProduct.lid R R).symm.toCoalgHom)

/-- `C ∧ D` is cocommutative when `C` and `D` are.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
instance [IsCocomm R C] [IsCocomm R D] (u : R →ₗc[R] C) (w : R →ₗc[R] D) :
    IsCocomm R (SmashProduct u w) where
  comm_comp_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Quotient.comul_mk]
    conv_rhs => rw [← comm_comul R x]
    induction comul (R := R) x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [_root_.TensorProduct.map_tmul, Submodule.mkQ_apply, comm_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]

variable {C' D' : Type w} [AddCommGroup C'] [Module R C'] [Coalgebra R C']
  [AddCommGroup D'] [Module R D'] [Coalgebra R D']

/-- The action of `∧` on morphisms: `f ∧ g : C ∧ D → C' ∧ D'`, `[c ⊗ d] ↦ [f c ⊗ g d]`, for
coalgebra maps preserving the points.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
noncomputable def map {u : R →ₗc[R] C} {w : R →ₗc[R] D} {u' : R →ₗc[R] C'} {w' : R →ₗc[R] D'}
    (f : C →ₗc[R] C') (g : D →ₗc[R] D') (hf : f (u 1) = u' 1) (hg : g (w 1) = w' 1) :
    SmashProduct u w →ₗc[R] SmashProduct u' w' := by
  let φ := Coalgebra.TensorProduct.map f g
  have h : smashRelations u w ≤ (smashRelations u' w').comap (φ : C ⊗[R] D →ₗ[R] C' ⊗[R] D') := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨d, rfl⟩)
    · exact Submodule.subset_span (.inl ⟨f c, by simp only [CoalgHomClass.counit_comp_apply,
        map_toLinearMap, map_sub, AlgebraTensorModule.map_tmul, LinearMap.coe_coe, hg, map_smul,
        hf, φ]⟩)
    · exact Submodule.subset_span (.inr ⟨g d, by simp only [CoalgHomClass.counit_comp_apply,
        map_toLinearMap, map_sub, AlgebraTensorModule.map_tmul, LinearMap.coe_coe, hf, map_smul,
        hg, φ]⟩)
  refine ⟨Submodule.mapQ _ _ (φ : C ⊗[R] D →ₗ[R] C' ⊗[R] D') h, ?_, ?_⟩
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp only [LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.coe_coe,
      Quotient.counit_mk, CoalgHomClass.counit_comp_apply])
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Quotient.comul_mk]
    rw [CoalgHom.coe_toLinearMap, ← CoalgHomClass.map_comp_comul_apply φ x]
    induction comul (R := R) x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [_root_.TensorProduct.map_tmul, Submodule.mkQ_apply,
        Submodule.mapQ_apply, LinearMap.coe_coe]
    | add a b ha hb => simp only [map_add, ha, hb]

end SmashProduct

end Coalgebra

/-- The smash product `∧ : CoAlg^aug_k × CoAlg^aug_k → CoAlg^aug_k`, `(C, D) ↦ C ∧ D` with
coaugmentation `[x ⊗ y]`, `(f, g) ↦ f ∧ g`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.1.25.
Catalogue: ht-def-smash-product-of-coaugmented-coalgebras. -/
noncomputable def CoaugCocommCoalgCat.smash :
    CoaugCocommCoalgCat R × CoaugCocommCoalgCat R ⥤ CoaugCocommCoalgCat R where
  obj X :=
    haveI := X.1.right.property
    haveI := X.2.right.property
    Under.mk (Y := ⟨CoalgCat.of R (SmashProduct X.1.hom.hom.toCoalgHom X.2.hom.hom.toCoalgHom),
      inferInstance⟩) (ObjectProperty.homMk (CoalgCat.ofHom (SmashProduct.coaugmentation _ _)))
  map {X Y} f :=
    have h₁ : f.1.right.hom.toCoalgHom (X.1.hom.hom.toCoalgHom 1) = Y.1.hom.hom.toCoalgHom 1 :=
      congr(($(Under.w f.1)).hom.toCoalgHom 1)
    have h₂ : f.2.right.hom.toCoalgHom (X.2.hom.hom.toCoalgHom 1) = Y.2.hom.hom.toCoalgHom 1 :=
      congr(($(Under.w f.2)).hom.toCoalgHom 1)
    Under.homMk (ObjectProperty.homMk (CoalgCat.ofHom (SmashProduct.map
      f.1.right.hom.toCoalgHom f.2.right.hom.toCoalgHom h₁ h₂))) (by
    apply ObjectProperty.hom_ext; apply CoalgCat.hom_ext; apply CoalgHom.ext_of_ring
    exact congrArg (Submodule.Quotient.mk (p := smashRelations _ _)) congr($h₁ ⊗ₜ[R] $h₂))
  map_id X := Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (CoalgCat.hom_ext _ _
    (CoalgHom.coe_linearMap_injective <| Submodule.linearMap_qext _ <|
      TensorProduct.ext' fun _ _ => rfl)))
  map_comp f g := by
    refine Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (CoalgCat.hom_ext _ _ ?_))
    refine CoalgHom.coe_linearMap_injective <| Submodule.linearMap_qext _ <|
      TensorProduct.ext' fun c d => ?_
    rfl

namespace SymmetricAlgebra

variable {R} {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]

attribute [local instance] coalgebraBialgebra

/-- The ideal `(ι x - 1)` of `Sym*(C)`, `x = u 1` the grouplike point of the coaugmentation `u`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
def reducedIdeal (u : R →ₗc[R] C) : Ideal (SymmetricAlgebra R C) := Ideal.span {ι R C (u 1) - 1}

/-- The ideal `(ι x - 1)` is a coideal of the bialgebra `Sym*(C)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
instance (u : R →ₗc[R] C) : ((reducedIdeal u).restrictScalars R).IsCoideal := by
  have hu := IsGroupLikeElem.map u ((isGroupLikeElem_self (R := R)).2 rfl)
  have hx : Ideal.Quotient.mk (reducedIdeal u) (ι R C (u 1)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (reducedIdeal u)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have key : reducedIdeal u ≤ RingHom.ker ((Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (reducedIdeal u)) (Ideal.Quotient.mkₐ R (reducedIdeal u))).comp
        (Bialgebra.comulAlgHom R _)) ⊓ RingHom.ker (Bialgebra.counitAlgHom R _) := by
    refine Ideal.span_le.2 (Set.singleton_subset_iff.2 (Submodule.mem_inf.2 ⟨?_, ?_⟩))
    · simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply,
        map_sub, comul_ι_coalgebra, hu.comul_eq_tmul_self, TensorProduct.map_tmul,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.map_tmul,
        Ideal.Quotient.mkₐ_eq_mk, hx, map_one, sub_self]
    · simp only [RingHom.mem_ker, Bialgebra.counitAlgHom_apply, map_sub, counit_ι_coalgebra,
        hu.counit_eq_one, Bialgebra.counit_one, sub_self]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h := RingHom.mem_ker.1 (Submodule.mem_inf.1 (key ht)).2; exact h
  · have h := RingHom.mem_ker.1 (Submodule.mem_inf.1 (key ht)).1; exact h

/-- The reduced symmetric algebra `Sym*_red(C) = Sym*(C) ⧸ (x - 1)` of a coalgebra `C` with
coaugmentation `u`, `x = u 1`: the left adjoint of `BiAlg_k → CoAlg^aug_k` on objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
abbrev Reduced (u : R →ₗc[R] C) : Type _ := SymmetricAlgebra R C ⧸ reducedIdeal u

/-- The bialgebra `Sym*_red(C)`, a quotient of the bialgebra `Sym*(C)` by a biideal.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
noncomputable instance (u : R →ₗc[R] C) : Bialgebra R (Reduced u) := inferInstance

/-- `Sym*_red(C)` is cocommutative when `C` is, so it lies in `BiAlg_k`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
instance [IsCocomm R C] (u : R →ₗc[R] C) : IsCocomm R (Reduced u) where
  comm_comp_comul := by
    have e : (Algebra.TensorProduct.comm R _ _).toAlgHom.comp
        (Bialgebra.comulAlgHom R (SymmetricAlgebra R C)) = Bialgebra.comulAlgHom R _ := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun c => ?_)
      show Algebra.TensorProduct.comm R _ _ (comul (R := R) (ι R C c)) = comul (R := R) (ι R C c)
      rw [comul_ι_coalgebra]
      conv_rhs => rw [← comm_comul R c]
      generalize comul (R := R) c = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => simp only [TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, comm_tmul]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Bialgebra.Quotient.comul_mk]
    have hx : Algebra.TensorProduct.comm R _ _ (comul (R := R) x) = comul (R := R) x :=
      congr($e x)
    conv_rhs => rw [← hx]
    generalize comul (R := R) x = y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, comm_tmul, Algebra.TensorProduct.comm_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The projection `Sym*(C) → Sym*_red(C)`, a bialgebra map.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
noncomputable def Reduced.mkBialgHom (u : R →ₗc[R] C) :
    SymmetricAlgebra R C →ₐc[R] Reduced u :=
  Bialgebra.Quotient.mkBialgHom _

variable {D : Type w} [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- The action of `Sym*_red` on a coalgebra map `f : C → D` preserving the points: `Sym* f`
descended to the quotients, `[ι c] ↦ [ι (f c)]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
noncomputable def Reduced.map {u : R →ₗc[R] C} {w : R →ₗc[R] D} (f : C →ₗc[R] D)
    (hf : f (u 1) = w 1) : Reduced u →ₐc[R] Reduced w := by
  let φ : SymmetricAlgebra R C →ₐ[R] SymmetricAlgebra R D := lift (ι R D ∘ₗ f.toLinearMap)
  have hφ : ∀ c, φ (ι R C c) = ι R D (f c) := fun c => lift_ι_apply _ c
  have h : reducedIdeal u ≤ (reducedIdeal w).comap φ := by
    refine Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ?_))
    simp only [map_sub, hφ, hf, map_one, Set.mem_singleton_iff]
  refine BialgHom.ofAlgHom (Ideal.quotientMapₐ _ φ h) ?_ ?_
  · refine Ideal.Quotient.algHom_ext R (SymmetricAlgebra.algHom_ext (LinearMap.ext fun c => ?_))
    simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk,
        Function.comp_apply, Ideal.quotient_map_mkₐ, hφ, Bialgebra.counitAlgHom_apply,
        Bialgebra.Quotient.counit_mk, counit_ι_coalgebra, CoalgHomClass.counit_comp_apply]
  · refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun a => ?_)
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => simp only [AlgHom.commutes]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
    | ι c =>
      show Algebra.TensorProduct.map (Ideal.quotientMapₐ _ φ h) (Ideal.quotientMapₐ _ φ h)
          (comul (R := R) (Ideal.Quotient.mk (reducedIdeal u) (ι R C c))) =
        comul (R := R) (Ideal.Quotient.mk (reducedIdeal w) (φ (ι R C c)))
      rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, hφ, comul_ι_coalgebra,
        comul_ι_coalgebra, ← CoalgHomClass.map_comp_comul_apply f c]
      generalize comul (R := R) c = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Algebra.TensorProduct.map_tmul, Ideal.quotient_map_mkₐ, hφ,
          LinearMap.coe_coe]
      | add a b ha hb => simp only [map_add, ha, hb]

variable (R) in
/-- The reduced symmetric algebra functor `Sym*_red : CoAlg^aug_k → BiAlg_k`,
`C ↦ Sym*(C) ⧸ (x - 1)`, `f ↦ Sym*(f)` descended to the quotients.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, p. 12, prose.
Catalogue: ht-con-reduced-symmetric-algebra-functor. -/
noncomputable def reducedFunctor : CoaugCocommCoalgCat R ⥤ CommCocommBialgCat.{u} R where
  obj X := ⟨CommBialgCat.of R (Reduced X.hom.hom.toCoalgHom),
    haveI := X.right.property; inferInstanceAs (IsCocomm R (Reduced X.hom.hom.toCoalgHom))⟩
  map {X Y} f := ObjectProperty.homMk <| CommBialgCat.ofHom <|
    Reduced.map f.right.hom.toCoalgHom congr(($(Under.w f)).hom.toCoalgHom 1)
  map_id _ := ObjectProperty.hom_ext _ (CommBialgCat.hom_ext (BialgHom.coe_toAlgHom_injective
    (Ideal.Quotient.algHom_ext R (SymmetricAlgebra.algHom_ext (LinearMap.ext fun c =>
      congrArg _ (lift_ι_apply _ c))))))
  map_comp {X Y Z} f g := by
    have hmk : ∀ {C D : CoaugCocommCoalgCat R} (k : C ⟶ D) (c : C.right.obj),
        Reduced.map k.right.hom.toCoalgHom congr(($(Under.w k)).hom.toCoalgHom 1)
          (Ideal.Quotient.mk _ (ι R _ c)) =
            Ideal.Quotient.mk _ (ι R _ (k.right.hom.toCoalgHom c)) :=
      fun _ c => congrArg _ (lift_ι_apply _ c)
    refine ObjectProperty.hom_ext _ (CommBialgCat.hom_ext (BialgHom.coe_toAlgHom_injective
      (Ideal.Quotient.algHom_ext R (SymmetricAlgebra.algHom_ext (LinearMap.ext fun c => ?_)))))
    exact (hmk (f ≫ g) c).trans ((hmk g _).symm.trans (congrArg _ (hmk f c).symm))

end SymmetricAlgebra

variable {R} in
/-- The module of indecomposables `Q = I/I²` of an augmented commutative `R`-algebra
`ε : A → R`, `I = ker ε` its augmentation ideal; an `R`-module.
See more: Hill–Hopkins–Ravenel, Nonexistence of Kervaire invariant one, §5.4.1, unnumbered.
Catalogue: ht-def-module-of-indecomposables. -/
abbrev Algebra.Indecomposables {A : Type v} [CommRing A] [Algebra R A] (ε : A →ₐ[R] R) :
    Type v :=
  (RingHom.ker ε).Cotangent

namespace Bialgebra

variable {R} {H : Type w} {H' : Type v} [Ring H] [Bialgebra R H] [CommRing H'] [Bialgebra R H']

/-- The ideal of `H'` generated by `φ(I_H)`, `I_H = ker ε_H`, for a bialgebra map `φ : H → H'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.9.
Catalogue: ht-def-cokernel-in-a-pointed-category. -/
def cokernelIdeal (φ : H →ₐc[R] H') : Ideal H' :=
  Ideal.span (φ '' (RingHom.ker (counitAlgHom R H) : Set H))

/-- The ideal generated by `φ(I_H)` is a coideal of `H'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.9.
Catalogue: ht-def-cokernel-in-a-pointed-category. -/
instance (φ : H →ₐc[R] H') : ((cokernelIdeal φ).restrictScalars R).IsCoideal := by
  have hq : ∀ b, Ideal.Quotient.mk (cokernelIdeal φ) (φ b) =
      algebraMap R (H' ⧸ cokernelIdeal φ) (counit b) := fun b => by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    refine Ideal.subset_span ⟨b - algebraMap R H (counit b), ?_,
      by simp only [map_sub, AlgHomClass.commutes]⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, counitAlgHom_apply, map_sub, counit_algebraMap,
        sub_self]
  have hT : ∀ t : H ⊗[R] H, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (cokernelIdeal φ))
      (Ideal.Quotient.mkₐ R (cokernelIdeal φ))
        (TensorProduct.map (φ : H →ₗ[R] H') (φ : H →ₗ[R] H') t) = TensorProduct.map
          (Algebra.linearMap R _ ∘ₗ counit) (Algebra.linearMap R _ ∘ₗ counit) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.coe_coe,
        Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, hq, LinearMap.coe_comp,
        Function.comp_apply, Algebra.linearMap_apply]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key : cokernelIdeal φ ≤ RingHom.ker ((Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (cokernelIdeal φ)) (Ideal.Quotient.mkₐ R (cokernelIdeal φ))).comp
        (comulAlgHom R H')) ⊓ RingHom.ker (counitAlgHom R H') := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : counit (R := R) a = 0 := ha
    have hc : comul (R := R) (φ a) =
        TensorProduct.map (φ : H →ₗ[R] H') (φ : H →ₗ[R] H') (comul a) :=
      (CoalgHomClass.map_comp_comul_apply φ a).symm
    refine Submodule.mem_inf.2 ⟨RingHom.mem_ker.2 ?_, RingHom.mem_ker.2
      (by simpa only [counitAlgHom_apply, CoalgHomClass.counit_comp_apply] using ha')⟩
    rw [AlgHom.comp_apply, comulAlgHom_apply, hc, hT, TensorProduct.map_comp, LinearMap.comp_apply,
      ← LinearMap.lTensor_comp_rTensor (f := (counit : H →ₗ[R] R)) (g := (counit : H →ₗ[R] R)),
      LinearMap.comp_apply, rTensor_counit_comul,
      LinearMap.lTensor_tmul, ha', tmul_zero, map_zero]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h := RingHom.mem_ker.1 (Submodule.mem_inf.1 (key ht)).2; exact h
  · have h := RingHom.mem_ker.1 (Submodule.mem_inf.1 (key ht)).1; exact h

/-- The cokernel `coker φ = H' ⧸ (φ(I_H))` of a map `φ : H → H'` of bialgebras, a bialgebra. It
plays the role of the cokernel of `φ` in the pointed category of bialgebras over `k` considered
in the source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.9.
Catalogue: ht-def-cokernel-in-a-pointed-category. -/
abbrev Cokernel (φ : H →ₐc[R] H') : Type v := H' ⧸ cokernelIdeal φ

/-- `coker φ` is cocommutative when `H'` is, so the cokernel of a map of `BiAlg_k` (commutative
cocommutative bialgebras) is again an object of `BiAlg_k`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.9.
Catalogue: ht-def-cokernel-in-a-pointed-category. -/
instance [IsCocomm R H'] (φ : H →ₐc[R] H') : IsCocomm R (Cokernel φ) where
  comm_comp_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Bialgebra.Quotient.comul_mk]
    conv_rhs => rw [← comm_comul R x]
    generalize comul (R := R) x = y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, comm_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]

end Bialgebra
