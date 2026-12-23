/-
Tests for equivalence of finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.CommModules.Equivalence
import Canon.Lemmas.TensorCat.CommModules.Regular
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.TC.Vect

/-!
# Tests for equivalent bimodule categories

* It is an equivalence relation, and it holds exactly when there are bimodule functors in both
  directions whose composites are isomorphic to the identities.
* The identity bimodule category is not equivalent to the zero one, although a bimodule functor
  to the zero one exists.
* The two projections make the vector spaces two bimodule categories over pairs of vector spaces
  and vector spaces; the underlying categories are the same and the bimodule categories are not
  equivalent; the same holds with the projections acting from the right.
* The pairs of vector spaces, acted on by pairs of vector spaces directly or with the two entries
  interchanged, are equivalent bimodule categories. So are the modules over a commutative algebra
  and the identity bimodule category of these modules.
-/

noncomputable section

namespace TensorCat.BimoduleEquivalentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N P : FinBimodCat k C D}

theorem refl : M.IsEquivalent M :=
  ⟨𝟙 M, inferInstanceAs (𝟭 M.carrier).IsEquivalence⟩

theorem trans (h : M.IsEquivalent N) (h' : N.IsEquivalent P) : M.IsEquivalent P := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  exact ⟨F ≫ G, inferInstanceAs (F.toFunctor ⋙ G.toFunctor).IsEquivalence⟩

theorem iff_exists_inverse :
    M.IsEquivalent N ↔
      ∃ (F : M ⟶ N) (G : N ⟶ M), Nonempty (F ≫ G ≅ 𝟙 M) ∧ Nonempty (G ≫ F ≅ 𝟙 N) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨G, h₁, h₂⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF
    exact ⟨F, G, h₁, h₂⟩
  · rintro ⟨F, G, ⟨e₁⟩, ⟨e₂⟩⟩
    let η : 𝟭 M.carrier ≅ F.toFunctor ⋙ G.toFunctor :=
      ⟨e₁.inv.1, e₁.hom.1, congrArg Subtype.val e₁.inv_hom_id, congrArg Subtype.val e₁.hom_inv_id⟩
    let ε : G.toFunctor ⋙ F.toFunctor ≅ 𝟭 N.carrier :=
      ⟨e₂.hom.1, e₂.inv.1, congrArg Subtype.val e₂.hom_inv_id, congrArg Subtype.val e₂.inv_hom_id⟩
    exact ⟨F, (CategoryTheory.Equivalence.mk F.toFunctor G.toFunctor η ε).isEquivalence_functor⟩

theorem symm (h : M.IsEquivalent N) : N.IsEquivalent M := by
  obtain ⟨F, G, h₁, h₂⟩ := iff_exists_inverse.1 h
  exact iff_exists_inverse.2 ⟨G, F, h₂, h₁⟩

theorem forall_isZero (h : M.IsEquivalent N) (hN : ∀ n : N.carrier, IsZero n) (m : M.carrier) :
    IsZero m := by
  obtain ⟨F, hF⟩ := h
  have := F.isRightExactLinear.1
  rw [IsZero.iff_id_eq_zero]
  exact F.toFunctor.map_injective ((hN _).eq_of_src _ _)

theorem regular_not_equivalent_zero (h : ¬ IsZero (𝟙_ C.carrier)) :
    ¬ (FinBimodCat.regular C).IsEquivalent (FinBimodCat.zero C C) := fun e =>
  h (forall_isZero e FinBimodCat.zero_isZero (𝟙_ C.carrier))

theorem exists_hom_regular_zero : Nonempty (FinBimodCat.regular C ⟶ FinBimodCat.zero C C) :=
  ⟨FinBimodCat.toZero _⟩

theorem regular_equivalent_commBimod (k S : Type w) [Field k] [CommRing S] [Algebra k S]
    [Module.Finite k S] [IsSemisimpleRing S] :
    (FinBimodCat.regular (CommModules.commAlg k S)).IsEquivalent
      (CommModules.commBimod k S S S) :=
  iff_exists_inverse.2 ⟨(CommModules.regularEquivalence k S).inv,
    (CommModules.regularEquivalence k S).hom, ⟨(CommModules.regularEquivalence k S).counit⟩,
    ⟨(CommModules.regularEquivalence k S).unit.symm⟩⟩

section Projections

open CommModules

attribute [local instance] moduleOfAlgebraModule

variable (k : Type w) [Field k]

/-- The vector spaces as a bimodule category over pairs of vector spaces and vector spaces,
through an algebra map from `k × k` to `k`. -/
def projBimod (p : (k × k) →ₐ[k] k) : FinBimodCat k (commAlg k (k × k)) (commAlg k k) :=
  letI : Algebra (k × k) k := p.toRingHom.toAlgebra
  haveI : IsScalarTower k (k × k) k := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  commBimod k (k × k) k k

theorem projBimod_carrier (p q : (k × k) →ₐ[k] k) :
    (projBimod k p).carrier = (projBimod k q).carrier :=
  rfl

/-- The line on which `(a, b)` acts as `a`. -/
def fstLine : (commAlg k (k × k)).carrier :=
  letI : Module (k × k) k := Module.compHom k (RingHom.fst k k)
  haveI : Module.Finite (k × k) k :=
    ⟨⟨{1}, eq_top_iff.2 fun x _ => by
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨(x, 0), mul_one x⟩⟩⟩
  FGModuleCat.of (k × k) k

theorem isZero_fstLine_action (m : (projBimod k (AlgHom.snd k k k)).carrier) :
    IsZero ((fstLine k : (commAlg k (k × k)).carrier) ⊙ₗ m) := by
  let _ : Algebra (k × k) k := (AlgHom.snd k k k).toRingHom.toAlgebra
  have : IsScalarTower k (k × k) k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  change z = 0
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add x y hx hy => exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
  | tmul x y =>
    have hy : y = ((1, 0) : k × k) • y := (one_mul (show k from y)).symm
    have hx : ((1, 0) : k × k) • x = 0 := zero_smul k x
    rw [hy, ← TensorProduct.smul_tmul, hx, TensorProduct.zero_tmul]
    rfl

theorem not_isZero_fstLine_action :
    ∃ m : (projBimod k (AlgHom.fst k k k)).carrier,
      ¬ IsZero ((fstLine k : (commAlg k (k × k)).carrier) ⊙ₗ m) := by
  refine ⟨FGModuleCat.of k k, fun h => ?_⟩
  let _ : Algebra (k × k) k := (AlgHom.fst k k k).toRingHom.toAlgebra
  let _ : Module (k × k) k := Module.compHom k (RingHom.fst k k)
  let mul : k →ₗ[k × k] k →ₗ[k × k] k :=
    LinearMap.mk₂ (k × k) (· * ·) (fun _ _ _ => add_mul _ _ _) (fun r _ _ => mul_assoc r.1 _ _)
      (fun _ _ _ => mul_add _ _ _) (fun r x y => mul_left_comm x r.1 y)
  have e : ((1 : k) ⊗ₜ[k × k] (1 : k)) = 0 := by
    have := congrArg (fun f => f.hom.hom ((1 : k) ⊗ₜ[k × k] (1 : k)))
      ((IsZero.iff_id_eq_zero _).1 h)
    exact this
  have := congrArg (TensorProduct.lift mul) e
  rw [TensorProduct.lift.tmul, map_zero] at this
  exact one_ne_zero ((one_mul (1 : k)).symm.trans this)

theorem projBimod_not_equivalent :
    ¬ (projBimod k (AlgHom.fst k k k)).IsEquivalent (projBimod k (AlgHom.snd k k k)) := by
  rintro ⟨F, hF⟩
  have := F.isRightExactLinear.1
  obtain ⟨m, hm⟩ := not_isZero_fstLine_action k
  have h : IsZero (F.toFunctor.obj ((fstLine k : (commAlg k (k × k)).carrier) ⊙ₗ m)) :=
    (isZero_fstLine_action k _).of_iso (Functor.LeftLinear.μₗIso F.toFunctor _ _).symm
  exact hm ((IsZero.iff_id_eq_zero _).2 (F.toFunctor.map_injective (h.eq_of_src _ _)))

/-- The vector spaces as a bimodule category over vector spaces and pairs of vector spaces,
through an algebra map from `k × k` to `k` on the right. -/
def projBimodRight (p : (k × k) →ₐ[k] k) : FinBimodCat k (commAlg k k) (commAlg k (k × k)) :=
  letI : Algebra (k × k) k := p.toRingHom.toAlgebra
  haveI : IsScalarTower k (k × k) k := IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  commBimod k k (k × k) k

/-- The two projections give bimodule categories with the same underlying category and the same
left action, which are not equivalent: the right action is part of the structure. -/
theorem projBimodRight_not_equivalent :
    ¬ (projBimodRight k (AlgHom.fst k k k)).IsEquivalent
      (projBimodRight k (AlgHom.snd k k k)) := by
  rintro ⟨F, hF⟩
  have := F.isRightExactLinear.1
  obtain ⟨m, hm⟩ := not_isZero_fstLine_action k
  have hz : IsZero ((F.toFunctor.obj m : (projBimodRight k (AlgHom.snd k k k)).carrier) ⊙ᵣ
      (fstLine k : (commAlg k (k × k)).carrier)) := isZero_fstLine_action k _
  have h : IsZero (F.toFunctor.obj ((m : (projBimodRight k (AlgHom.fst k k k)).carrier) ⊙ᵣ
      (fstLine k : (commAlg k (k × k)).carrier))) :=
    hz.of_iso (Functor.RightLinear.μᵣIso F.toFunctor _ _).symm
  exact hm ((IsZero.iff_id_eq_zero _).2 (F.toFunctor.map_injective (h.eq_of_src _ _)))

/-- The pairs `k × k` as an algebra over themselves through an automorphism. -/
@[reducible]
def twistAlgebra (σ : (k × k) ≃ₐ[k] (k × k)) : Algebra (k × k) (k × k) :=
  σ.toAlgHom.toRingHom.toAlgebra

theorem isScalarTower_twist (σ : (k × k) ≃ₐ[k] (k × k)) :
    @IsScalarTower k (k × k) (k × k) Algebra.toSMul (twistAlgebra k σ).toSMul Algebra.toSMul :=
  letI := twistAlgebra k σ
  IsScalarTower.of_algebraMap_eq (R := k) (S := k × k) (A := k × k) fun r => (σ.commutes r).symm

/-- The pairs of vector spaces as a bimodule category over pairs of vector spaces and vector
spaces, through an automorphism of the algebra `k × k`. -/
def twistBimod (σ : (k × k) ≃ₐ[k] (k × k)) : FinBimodCat k (commAlg k (k × k)) (commAlg k k) :=
  letI := twistAlgebra k σ
  haveI := isScalarTower_twist k σ
  commBimod k (k × k) k (k × k)

/-- The two entries of `k × k` interchanged. -/
def swap : (k × k) ≃ₐ[k] (k × k) :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ => rfl

theorem twistBimod_equivalent_self (σ : (k × k) ≃ₐ[k] (k × k)) :
    (twistBimod k σ).IsEquivalent (commBimod k (k × k) k (k × k)) := by
  have := isScalarTower_twist k σ
  exact symm ⟨changeAlg k (k × k) k (iS := twistAlgebra k σ) (iS' := Algebra.id (k × k))
    σ.symm (fun s => σ.symm_apply_apply s) (fun t => σ.symm.commutes t),
    isEquivalence_restrict σ.symm⟩

theorem twistBimod_swap_equivalent :
    (twistBimod k (swap k)).IsEquivalent (twistBimod k AlgEquiv.refl) :=
  trans (twistBimod_equivalent_self k _) (symm (twistBimod_equivalent_self k _))

end Projections

end TensorCat.BimoduleEquivalentSanity

end
