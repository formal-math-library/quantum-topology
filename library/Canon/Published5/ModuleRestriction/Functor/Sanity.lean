/-
Tests of the restriction functor along an algebra map.
-/
import Canon.Published5.ModuleRestriction.Functor
import Canon.Lemmas.Hadic.ModuleCategory
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `Canon.Published5.ModuleRestriction.Functor`

The restriction functor is computed on modules and on morphisms; restriction along the identity
and along a composite is the identity and the composite of restrictions.  It is faithful, and full
along a surjective map.  Restriction along the structure map `k⟦X⟧ → B` forgets the action of `B`;
for `B = ℚ⟦X⟧[T]` it is not full.  For the map of monoid algebras of a homomorphism `f : G → G'` an
element `g` acts on the restricted module as `f g`.
-/

namespace Published5.ModuleRestrictionSanity

open CategoryTheory PowerSeries Hadic

universe u v w

/-! ### The functor -/

section Functor

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B]

/-- On the restricted module an element `a` of `A` acts as `φ a`. -/
theorem restriction_obj_ρ (φ : A →ₐ[k⟦X⟧] B) (M : TopologicallyFreeModule k B) (a : A) :
    ((restriction φ).obj M).ρ a = M.ρ (φ a) :=
  rfl

/-- A morphism is kept as it is. -/
theorem restriction_map_val (φ : A →ₐ[k⟦X⟧] B) {M N : TopologicallyFreeModule k B} (f : M ⟶ N) :
    ((restriction φ).map f).1 = f.1 :=
  rfl

/-- Restriction along the identity changes nothing. -/
theorem restriction_id_obj (M : TopologicallyFreeModule k A) :
    (restriction (AlgHom.id k⟦X⟧ A)).obj M = M :=
  rfl

/-- Restriction along a composite is restriction along one map after the other. -/
theorem restriction_comp {C : Type*} [Ring C] [Algebra k⟦X⟧ C] (φ : A →ₐ[k⟦X⟧] B)
    (ψ : B →ₐ[k⟦X⟧] C) : restriction (ψ.comp φ) = restriction ψ ⋙ restriction φ :=
  rfl

/-- Restriction is faithful. -/
theorem restriction_faithful (φ : A →ₐ[k⟦X⟧] B) : (restriction φ).Faithful where
  map_injective {M N} _ _ h := Subtype.ext
    (congrArg (fun l : (restriction φ).obj M ⟶ (restriction φ).obj N => l.1) h)

/-- Restriction along a surjective map is full. -/
theorem restriction_full {φ : A →ₐ[k⟦X⟧] B} (hφ : Function.Surjective φ) :
    (restriction φ).Full where
  map_surjective f := ⟨⟨f.1, fun b => by
    obtain ⟨a, rfl⟩ := hφ b
    exact f.2 a⟩, rfl⟩

/-- Restriction along the structure map `k⟦X⟧ → B` forgets the action of `B`: two modules on the
same `V[[h]]` become equal. -/
theorem restriction_ofId_obj {V : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ ρ' : B →ₐ[k⟦X⟧] FormalSeries (Module.End k V)) :
    (restriction (Algebra.ofId k⟦X⟧ B)).obj { V := V, ρ := ρ } =
      (restriction (Algebra.ofId k⟦X⟧ B)).obj { V := V, ρ := ρ' } := by
  have h : ρ.comp (Algebra.ofId k⟦X⟧ B) = ρ'.comp (Algebra.ofId k⟦X⟧ B) := Subsingleton.elim _ _
  exact congrArg (fun σ => ({ V := V, ρ := σ } : TopologicallyFreeModule k k⟦X⟧)) h

end Functor

/-! ### Examples -/

section Group

variable {k : Type u} [CommRing k] {G G' : Type*} [Monoid G] [Monoid G']

/-- The map of monoid algebras over `k⟦X⟧` that a homomorphism `f` induces. -/
noncomputable def groupMap (k : Type u) [CommRing k] (f : G →* G') :
    MonoidAlgebra k⟦X⟧ G →ₐ[k⟦X⟧] MonoidAlgebra k⟦X⟧ G' :=
  (MonoidAlgebra.mapDomainBialgHom k⟦X⟧ f : MonoidAlgebra k⟦X⟧ G →ₐ[k⟦X⟧] MonoidAlgebra k⟦X⟧ G')

/-- For a homomorphism `f : G → G'` restriction is the pullback of representations: an element `g`
of `G` acts as `f g`. -/
theorem restriction_groupMap_ρ_of (f : G →* G')
    (M : TopologicallyFreeModule k (MonoidAlgebra k⟦X⟧ G')) (g : G) :
    ((restriction (groupMap k f)).obj M).ρ (MonoidAlgebra.of k⟦X⟧ G g) =
      M.ρ (MonoidAlgebra.of k⟦X⟧ G' (f g)) :=
  congrArg M.ρ (MonoidAlgebra.mapDomainBialgHom_single f g 1)

end Group

section Polynomial

/-- The module of rank one over `ℚ⟦X⟧[T]` on which `T` acts by the number `c`. -/
noncomputable def weightModule (c : ℚ) : TopologicallyFreeModule ℚ (Polynomial ℚ⟦X⟧) where
  V := ℚ
  ρ := Polynomial.aeval (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ ℚ)) (C c))

/-- In the module of weight `c` the variable `T` acts by `c`. -/
theorem weightModule_ρ_X (c : ℚ) :
    (weightModule c).ρ Polynomial.X =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ (weightModule c).V)) (C c) :=
  Polynomial.aeval_X (R := ℚ⟦X⟧) (A := FormalSeries (Module.End ℚ ℚ))
    (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ ℚ)) (C c))

/-- Two modules on which an element acts by different numbers are not isomorphic, unless they are
zero. -/
theorem isEmpty_iso_of_ne {A : Type v} [Ring A] [Algebra ℚ⟦X⟧ A]
    {M N : TopologicallyFreeModule ℚ A} (h0 : Nontrivial M.V) {a : A} {c d : ℚ}
    (hM : M.ρ a = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C c))
    (hN : N.ρ a = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ N.V)) (C d)) (h : c ≠ d) :
    IsEmpty (M ≅ N) := by
  refine ⟨fun e => ?_⟩
  have h1 := e.hom.2 a
  rw [hM, hN] at h1
  have h2 := intertwines_algebraMap e.hom.1 (C d : ℚ⟦X⟧)
  have h3 : FormalHom.comp e.hom.1 (FormalHom.ofSeries (FormalSeries.toPowerSeries
      (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C c)))) =
    FormalHom.comp e.hom.1 (FormalHom.ofSeries (FormalSeries.toPowerSeries
      (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C d)))) := h1.trans (Eq.symm h2)
  have h4 : FormalHom.comp e.inv.1 e.hom.1 = FormalHom.const LinearMap.id :=
    congrArg Subtype.val e.hom_inv_id
  have h5 := congrArg (FormalHom.comp e.inv.1) h3
  rw [← FormalHom.comp_assoc, ← FormalHom.comp_assoc, h4, FormalHom.const_id_comp,
    FormalHom.const_id_comp] at h5
  obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
  have h6 := LinearMap.congr_fun (congrFun h5 0) v
  rw [FormalSeries.algebraMap_apply, FormalSeries.algebraMap_apply, FormalHom.ofSeries_apply,
    FormalHom.ofSeries_apply, coeff_map, coeff_map, coeff_zero_C, coeff_zero_C,
    Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h6
  exact h (smul_left_injective ℚ hv h6)

/-- Restriction along the structure map `ℚ⟦X⟧ → ℚ⟦X⟧[T]` is not full: it makes the modules on which
`T` acts by `0` and by `1` equal, and these are not isomorphic. -/
theorem not_full_restriction_ofId :
    ¬ (restriction (Algebra.ofId ℚ⟦X⟧ (Polynomial ℚ⟦X⟧))).Full := fun _ =>
  have := restriction_faithful (Algebra.ofId ℚ⟦X⟧ (Polynomial ℚ⟦X⟧))
  have h : IsEmpty (weightModule 0 ≅ weightModule 1) :=
    isEmpty_iso_of_ne (inferInstanceAs (Nontrivial ℚ)) (weightModule_ρ_X 0) (weightModule_ρ_X 1)
      zero_ne_one
  h.false ((restriction (Algebra.ofId ℚ⟦X⟧ (Polynomial ℚ⟦X⟧))).preimageIso
    (eqToIso (restriction_ofId_obj (weightModule 0).ρ (weightModule 1).ρ)))

end Polynomial

end Published5.ModuleRestrictionSanity
