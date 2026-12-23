/-
Tests for the monoidal categories of bimodule endofunctors.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.TensorBimodule
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.KongZheng.Identity.RegularEval
import Canon.Lemmas.TensorCat.VecGBimoduleEnd
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.FinBimodEnd
import Canon.TensorCat.TC.Vect
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Tests for the category of bimodule endofunctors

* In `endCat` the product `F ⊗ G` applies `G` first, in `oppositeEndCat` it applies `F` first;
  the units are the identity functor, a product of morphisms is the horizontal composite and sums
  and scalar multiples are taken objectwise.
* The objects are exactly the bimodule functors and the morphisms exactly the bimodule
  transformations.
* For the identity bimodule category `endCat` is monoidally equivalent to the Drinfeld centre
  and `oppositeEndCat` to the centre with reversed tensor product.
* For the modules over a finite-dimensional algebra over vector spaces, restriction of scalars
  along an endomorphism `φ` is an object of `oppositeEndCat`; the product of those of `φ` and `ψ`
  is that of `φ ∘ ψ`. For pairs of scalars the product is not symmetric, so the two orders differ.
* An object need not be exact: on the modules over the dual numbers take `m ↦ m / ε m`.
* For vector spaces as a module category over vector spaces graded by a finite group `G`,
  `oppositeEndCat` is monoidally equivalent to the representations of `G`, so it has duals.
* There an object whose functor is isomorphic to the identity need not be isomorphic to the unit:
  tensoring with the sign representation of the group with two elements.
* For the zero bimodule category all objects are isomorphic, and a constant functor at a nonzero
  object underlies no object.
-/

noncomputable section

namespace TensorCat.FinBimodEndSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory FinBimodCat

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

theorem endCat_tensor_obj (F G : M.endCat) (m : M.carrier) :
    ((endCat.toHom M).obj (F ⊗ G)).toFunctor.obj m =
      ((endCat.toHom M).obj F).toFunctor.obj (((endCat.toHom M).obj G).toFunctor.obj m) :=
  rfl

theorem oppositeEndCat_tensor_obj (F G : M.oppositeEndCat) (m : M.carrier) :
    ((oppositeEndCat.toHom M).obj (F ⊗ G)).toFunctor.obj m =
      ((oppositeEndCat.toHom M).obj G).toFunctor.obj
        (((oppositeEndCat.toHom M).obj F).toFunctor.obj m) :=
  rfl

theorem endCat_unit : (endCat.toHom M).obj (𝟙_ M.endCat) = 𝟙 M :=
  rfl

theorem oppositeEndCat_unit : (oppositeEndCat.toHom M).obj (𝟙_ M.oppositeEndCat) = 𝟙 M :=
  rfl

theorem endCat_whiskerLeft_app (F : M.endCat) {G G' : M.endCat} (η : G ⟶ G') (m : M.carrier) :
    ((endCat.toHom M).map (F ◁ η)).1.app m =
      ((endCat.toHom M).obj F).toFunctor.map (((endCat.toHom M).map η).1.app m) :=
  rfl

theorem oppositeEndCat_whiskerRight_app {F F' : M.oppositeEndCat} (η : F ⟶ F')
    (G : M.oppositeEndCat) (m : M.carrier) :
    ((oppositeEndCat.toHom M).map (η ▷ G)).1.app m =
      ((oppositeEndCat.toHom M).obj G).toFunctor.map (((oppositeEndCat.toHom M).map η).1.app m) :=
  rfl

theorem endCat_smul_add_app {F G : M.endCat} (r : k) (η θ : F ⟶ G) (m : M.carrier) :
    ((endCat.toHom M).map (r • η + θ)).1.app m =
      r • ((endCat.toHom M).map η).1.app m + ((endCat.toHom M).map θ).1.app m :=
  rfl

theorem oppositeEndCat_smul_add_app {F G : M.oppositeEndCat} (r : k) (η θ : F ⟶ G)
    (m : M.carrier) :
    ((oppositeEndCat.toHom M).map (r • η + θ)).1.app m =
      r • ((oppositeEndCat.toHom M).map η).1.app m +
        ((oppositeEndCat.toHom M).map θ).1.app m :=
  rfl

theorem oppositeEndCat_toHom_isEquivalence : (oppositeEndCat.toHom M).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun η => ⟨η, rfl⟩⟩
  essSurj := ⟨fun F => ⟨F, ⟨Iso.refl _⟩⟩⟩

theorem endCat_toHom_isEquivalence : (endCat.toHom M).IsEquivalence where
  faithful := ⟨fun h => congrArg Quiver.Hom.mop h⟩
  full := ⟨fun η => ⟨Quiver.Hom.mop η, rfl⟩⟩
  essSurj := ⟨fun F => ⟨MonoidalOpposite.mop F, ⟨Iso.refl _⟩⟩⟩

theorem endCat_regular_monoidal_equivalence_centre (C : FinTensorCat.{w, v, u} k) :
    ∃ F : (regular C).endCat ⥤ (DrinfeldCenter.linearMonoidalCat k C.carrier).carrier,
      F.IsEquivalence ∧ Nonempty F.Monoidal :=
  ⟨regularEval C, inferInstance, ⟨inferInstance⟩⟩

theorem oppositeEndCat_regular_monoidal_equivalence_centre (C : FinTensorCat.{w, v, u} k) :
    ∃ F : (regular C).oppositeEndCat ⥤
        (DrinfeldCenter.linearMonoidalCat k C.carrier).carrierᴹᵒᵖ,
      F.IsEquivalence ∧ Nonempty F.Monoidal :=
  ⟨(MonoidalOpposite.mopMopEquivalence (regular C).oppositeEndCat.carrier).inverse ⋙
      (regularEval C).mopLift,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
      (inferInstanceAs (regularEval C).mopLift.IsEquivalence),
    ⟨@Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ _ _ inferInstance
      (show (regularEval C).mopLift.Monoidal from inferInstance)⟩⟩

theorem zero_nonempty_iso (F G : (zero C D).oppositeEndCat) : Nonempty (F ≅ G) :=
  nonempty_iso_of_isZero zero_isZero ((oppositeEndCat.toHom _).obj F)
    ((oppositeEndCat.toHom _).obj G)

theorem toFunctor_ne_const (F : M.endCat) {m₀ : M.carrier} (hm : ¬ IsZero m₀) :
    ((endCat.toHom M).obj F).toFunctor ≠ (Functor.const M.carrier).obj m₀ := by
  intro h
  have := ((endCat.toHom M).obj F).isRightExactLinear.1
  rw [h] at this
  obtain ⟨z, hz⟩ := exists_isZero M
  refine hm ((IsZero.iff_id_eq_zero m₀).2 ?_)
  exact ((Functor.const M.carrier).obj m₀).map_zero z z

section Modules

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

/-- The modules over a finite-dimensional algebra as a bimodule category over vector spaces. -/
def modules : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) where
  carrier := FGModuleCat.{w} A
  leftAction := FiniteModules.vectLeftAction k A
  rightAction := FiniteModules.vectRightAction k A
  bimodule := FiniteModules.vectBimoduleCategory k A
  isFiniteAbelian := FiniteModules.isFiniteAbelian k A
  leftAction_bilinear := FiniteModules.isRightExactBilinear_vectLeftAction k A
  rightAction_bilinear := FiniteModules.isRightExactBilinear_vectRightAction k A

variable {A}

/-- Restriction of scalars along an endomorphism of the algebra. -/
def restrict (φ : A →ₐ[k] A) : modules k A ⟶ modules k A :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.restrictFunctor k φ)
    (FiniteModules.isRightExactLinear_restrictFunctor k φ)

/-- Restriction of scalars as an object of `oppositeEndCat`. -/
def restrictEnd (φ : A →ₐ[k] A) : (modules k A).oppositeEndCat :=
  restrict k φ

variable {k}

/-- Over vector spaces every natural transformation is a bimodule transformation. -/
theorem isBimoduleTransformation_vect
    {M N : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)} {F G : M ⟶ N}
    (η : F.toFunctor ⟶ G.toFunctor) : IsBimoduleTransformation
      (FinTensorCat.vect k).carrier (FinTensorCat.vect k).carrier η := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  let _ : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  let _ : F.toFunctor.LeftLinear (FGModuleCat.{w} k) := F.leftLinear
  let _ : F.toFunctor.RightLinear (FGModuleCat.{w} k) := F.rightLinear
  let _ : G.toFunctor.LeftLinear (FGModuleCat.{w} k) := G.leftLinear
  let _ : G.toFunctor.RightLinear (FGModuleCat.{w} k) := G.rightLinear
  exact FiniteModules.isBimoduleTransformation_of_natTrans M.leftAction_bilinear
    M.rightAction_bilinear F.isRightExactLinear η

/-- Isomorphic functors of modules are isomorphic objects. -/
def isoOfNatIso {F G : modules k A ⟶ modules k A} (e : F.toFunctor ≅ G.toFunctor) :
    @Iso (modules k A).oppositeEndCat _ F G where
  hom := ⟨e.hom, isBimoduleTransformation_vect e.hom⟩
  inv := ⟨e.inv, isBimoduleTransformation_vect e.inv⟩
  hom_inv_id := BimoduleFunctor.hom_ext e.hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext e.inv_hom_id

/-- **Values.**  The product of the restrictions along `φ` and `ψ` is the restriction along the
composite `φ ∘ ψ`. -/
theorem oppositeEndCat_restrict_tensor : ∀ (k A : Type w) [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] (φ ψ : A →ₐ[k] A),
    Nonempty (restrictEnd k φ ⊗ restrictEnd k ψ ≅ restrictEnd k (φ.comp ψ)) :=
  fun k _ _ _ _ _ φ ψ => ⟨isoOfNatIso (F := restrict k φ ≫ restrict k ψ)
    (NatIso.ofComponents (fun _ => Iso.refl _))⟩

end Modules

section Exact

attribute [local instance] FiniteModules.finite_dualNumber isNoetherianRing_dualNumber

open DualNumber in
/-- **Right exact functors count, exact or not.**  On the modules over the dual numbers the functor
`m ↦ m / ε m` is an object, and it does not preserve monomorphisms. -/
theorem exists_not_preservesFiniteLimits : ∀ (k : Type w) [Field k],
    ∃ (M : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (F : M.oppositeEndCat),
      ¬ PreservesFiniteLimits ((oppositeEndCat.toHom M).obj F).toFunctor := by
  intro k _
  let J : Ideal (DualNumber k) := Ideal.span {ε}
  refine ⟨modules k (DualNumber k), FiniteModules.vectBimoduleFunctor k
    (FiniteModules.quotFunctor J) (FiniteModules.isRightExactLinear_quotFunctor k J), fun h => ?_⟩
  have h' : PreservesFiniteLimits (FiniteModules.quotFunctor J) := h
  have := mono_epsIncl k
  have hm : Mono ((FiniteModules.quotFunctor J).map (epsIncl k)) := inferInstance
  let q : (FiniteModules.quotFunctor J).obj (epsObj k) := Submodule.Quotient.mk (epsGen k)
  have hq : ((FiniteModules.quotFunctor J).map (epsIncl k)).hom.hom q = 0 := by
    refine (Submodule.Quotient.mk_eq_zero (J • ⊤ : Submodule (DualNumber k) (DualNumber k))).2 ?_
    have h1 : (ε : DualNumber k) * 1 ∈ (J • ⊤ : Submodule (DualNumber k) (DualNumber k)) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    rwa [mul_one] at h1
  have h0 : q = 0 := FiniteModules.injective_of_mono _ (hq.trans (map_zero _).symm)
  have hJ : (J • ⊤ : Submodule (DualNumber k) (epsObj k)) ≤ ⊥ :=
    Submodule.smul_le.2 fun r hr x _ => by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 x.2
      refine (Submodule.mem_bot _).2 (Subtype.ext ?_)
      change a * ε * x.1 = 0
      rw [← hb, mul_mul_mul_comm, eps_mul_eps, mul_zero]
  exact epsGen_ne_zero k (hJ ((Submodule.Quotient.mk_eq_zero _).1 h0))

end Exact

section Pairs

variable (k : Type w) [Field k]

/-- The modules over `k × k` as a bimodule category over vector spaces. -/
abbrev pairModules : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) :=
  modules k (k × k)

/-- `(a, b) ↦ (a, a)`. -/
def diag : (k × k) →ₐ[k] k × k :=
  AlgHom.prod (AlgHom.fst k k k) (AlgHom.fst k k k)

/-- `(a, b) ↦ (b, a)`. -/
def exchange : (k × k) →ₐ[k] k × k :=
  AlgHom.prod (AlgHom.snd k k k) (AlgHom.fst k k k)

theorem restrict_comp_not_iso :
    ∃ m : (pairModules k).carrier,
      IsEmpty ((restrict k (exchange k)).toFunctor.obj
          ((restrict k (diag k)).toFunctor.obj m) ≅
        (restrict k (diag k)).toFunctor.obj
          ((restrict k (exchange k)).toFunctor.obj m)) := by
  refine ⟨FGModuleCat.of (k × k) (k × k), ⟨fun i => ?_⟩⟩
  let N := (FiniteModules.restrictFunctor k (exchange k)).obj
    ((FiniteModules.restrictFunctor k (diag k)).obj (FGModuleCat.of (k × k) (k × k)))
  let P := (FiniteModules.restrictFunctor k (diag k)).obj
    ((FiniteModules.restrictFunctor k (exchange k)).obj (FGModuleCat.of (k × k) (k × k)))
  let e : N ≅ P := i
  have key : ∀ x : N, ((1, 0) : k × k) • x = 0 := by
    intro x
    change (diag k (exchange k ((1, 0) : k × k))) • (show k × k from x) = (0 : k × k)
    have h0 : diag k (exchange k ((1, 0) : k × k)) = 0 := by ext <;> simp [diag, exchange]
    rw [h0]
    exact zero_smul _ _
  have key2 : ∀ x : P, ((1, 0) : k × k) • x = x := by
    intro x
    change (exchange k (diag k ((1, 0) : k × k))) • (show k × k from x) = (show k × k from x)
    have h1 : exchange k (diag k ((1, 0) : k × k)) = 1 := by ext <;> simp [diag, exchange]
    rw [h1]
    exact one_smul _ _
  have h₀ : ∀ x : N, e.hom.hom.hom x = 0 := by
    intro x
    have h := e.hom.hom.hom.map_smul ((1, 0) : k × k) x
    rw [key x, map_zero] at h
    exact (key2 _).symm.trans h.symm
  have h₁ : ∀ x : P, e.hom.hom.hom (e.inv.hom.hom x) = x := fun x =>
    congrArg (fun f => f.hom.hom x) e.inv_hom_id
  exact (one_ne_zero : (1 : k × k) ≠ 0) ((h₁ (show P from (1 : k × k))).symm.trans (h₀ _))

theorem endCat_not_commutative :
    ∃ F G : (pairModules k).endCat, IsEmpty (F ⊗ G ≅ G ⊗ F) := by
  obtain ⟨m, hm⟩ := restrict_comp_not_iso k
  refine ⟨MonoidalOpposite.mop (restrict k (exchange k)),
    MonoidalOpposite.mop (restrict k (diag k)), ⟨fun i => hm.false ?_⟩⟩
  let j := (endCat.toHom _).mapIso i
  exact ⟨j.hom.1.app m, j.inv.1.app m,
    congrArg (fun t => t.1.app m) j.hom_inv_id, congrArg (fun t => t.1.app m) j.inv_hom_id⟩

theorem oppositeEndCat_not_commutative :
    ∃ F G : (pairModules k).oppositeEndCat, IsEmpty (F ⊗ G ≅ G ⊗ F) := by
  obtain ⟨m, hm⟩ := restrict_comp_not_iso k
  refine ⟨restrict k (diag k), restrict k (exchange k), ⟨fun i => hm.false ?_⟩⟩
  let j := (oppositeEndCat.toHom _).mapIso i
  exact ⟨j.hom.1.app m, j.inv.1.app m,
    congrArg (fun t => t.1.app m) j.hom_inv_id, congrArg (fun t => t.1.app m) j.inv_hom_id⟩

theorem oppositeEndCat_not_iso_unit :
    ∃ F : (pairModules k).oppositeEndCat, IsEmpty (F ≅ 𝟙_ (pairModules k).oppositeEndCat) := by
  refine ⟨restrict k (diag k), ⟨fun i => ?_⟩⟩
  let j := (oppositeEndCat.toHom _).mapIso i
  let M₀ := FGModuleCat.of (k × k) (k × k)
  let e : (FiniteModules.restrictFunctor k (diag k)).obj M₀ ≅ M₀ :=
    ⟨j.hom.1.app M₀, j.inv.1.app M₀, congrArg (fun t => t.1.app M₀) j.hom_inv_id,
      congrArg (fun t => t.1.app M₀) j.inv_hom_id⟩
  have key : ∀ x : (FiniteModules.restrictFunctor k (diag k)).obj M₀,
      ((0, 1) : k × k) • x = 0 := by
    intro x
    change diag k ((0, 1) : k × k) • (show k × k from x) = (0 : k × k)
    have h0 : diag k ((0, 1) : k × k) = 0 := by ext <;> simp [diag]
    rw [h0]
    exact zero_smul _ _
  have h := e.hom.hom.hom.map_smul ((0, 1) : k × k) (e.inv.hom.hom (1 : k × k))
  rw [key, map_zero] at h
  have h1 : e.hom.hom.hom (e.inv.hom.hom (1 : k × k)) = (1 : k × k) :=
    congrArg (fun f => f.hom.hom (1 : k × k)) e.inv_hom_id
  have h2 : (0 : k × k) = ((0, 1) : k × k) • (1 : k × k) := h.trans (congrArg _ h1)
  exact one_ne_zero (congrArg Prod.snd (h2.trans (mul_one _))).symm

end Pairs

theorem oppositeEndCat_vecG_monoidal_equivalence_rep (k G : Type) [Field k] [Group G] [Finite G] :
    ∃ F : Action (FGModuleCat.{0} k) G ⥤ (VecG.forgetBimodule k G).oppositeEndCat,
      F.IsEquivalence ∧ Nonempty F.Monoidal :=
  ⟨VecG.repBimodFunctor k G, inferInstance, ⟨inferInstance⟩⟩

/-- **Duals.**  Over graded vector spaces every endofunctor of vector spaces has a dual. -/
theorem nonempty_rightRigidCategory (k G : Type) [Field k] [Group G] [Finite G] :
    Nonempty (RightRigidCategory (VecG.forgetBimodule k G).oppositeEndCat) := by
  let e := (VecG.repBimodFunctor k G).asEquivalence
  let _ : e.functor.Monoidal := VecG.repBimodFunctorMonoidal k G
  let _ := e.inverseMonoidal
  exact ⟨rightRigidCategoryOfEquivalence e.symm.toAdjunction⟩

/-- The line on which the units of the integers act by their sign. -/
def signLine : Action (FGModuleCat.{0} ℚ) ℤˣ where
  V := FGModuleCat.of ℚ ℚ
  ρ :=
    { toFun g := FGModuleCat.ofHom (((g : ℤ) : ℚ) • LinearMap.id)
      map_one' := FGModuleCat.hom_ext (LinearMap.ext fun x => by
        change (((1 : ℤˣ) : ℤ) : ℚ) * (show ℚ from x) = x
        simp)
      map_mul' g h := FGModuleCat.hom_ext (LinearMap.ext fun x => by
        change (((g * h : ℤˣ) : ℤ) : ℚ) * (show ℚ from x) = (g : ℤ) * ((h : ℤ) * (show ℚ from x))
        push_cast
        ring) }

/-- **Which transformations count.**  Tensoring with the line on which the units of the integers act
by their sign is the identity as a functor, but it is not isomorphic to the unit: no isomorphism
commutes with the action of graded vector spaces. -/
theorem exists_toFunctor_iso_not_iso_unit : ∃ F : (VecG.forgetBimodule ℚ ℤˣ).oppositeEndCat,
    Nonempty (((oppositeEndCat.toHom _).obj F).toFunctor ≅ 𝟭 _) ∧
      IsEmpty (F ≅ 𝟙_ (VecG.forgetBimodule ℚ ℤˣ).oppositeEndCat) := by
  refine ⟨(VecG.repBimodFunctor ℚ ℤˣ).obj signLine, ⟨?_⟩, ⟨fun i => ?_⟩⟩
  · exact rightUnitorNatIso (FGModuleCat.{0} ℚ)
  · let j : signLine ≅ 𝟙_ _ :=
      (VecG.repBimodFunctor ℚ ℤˣ).preimageIso (i ≪≫ VecG.repBimodUnitIso ℚ ℤˣ)
    let f : ℚ →ₗ[ℚ] ℚ := j.hom.hom.hom.hom
    have h : f (((-1 : ℤˣ) : ℤ) * 1) = f 1 :=
      congrArg (fun t => t.hom.hom (1 : ℚ)) (j.hom.comm (-1))
    have h1 : f 1 = 0 := by
      have h2 : f (((-1 : ℤˣ) : ℤ) * 1) = -f 1 := by simp
      linarith
    have h3 : j.inv.hom.hom.hom (f 1) = (1 : ℚ) :=
      congrArg (fun t => t.hom.hom.hom (1 : ℚ)) j.hom_inv_id
    rw [h1, map_zero] at h3
    exact zero_ne_one (α := ℚ) h3

end TensorCat.FinBimodEndSanity

end
