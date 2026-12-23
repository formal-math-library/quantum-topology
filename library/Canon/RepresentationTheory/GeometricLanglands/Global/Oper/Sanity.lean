import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.FreeQuotient
import Canon.RepresentationTheory.GeometricLanglands.Global.Oper

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open ComplementaryLemmas ComplementaryLemmas.ModuleFamilies ComplementaryLemmas.ShriekSheafFormalism
open scoped MonObj

universe w v u

namespace ComplementaryLemmas.QuotientSheavesSanity

/-- The pullback to `Y` of a D-module on `K\Y` lies in the heart of `D(Y)`.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
theorem property_quotientPullback {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism.{w} C) [IsCoherent F] (K : C) [GrpObj K] {Y : C} [ModObj K Y]
    (perv : ObjectProperty (F.D Y)) (M : F.QuotientSheaves K perv) :
    perv ((quotientPullback F K perv).obj M) :=
  M.property

/-- The pullbacks of a D-module on `K\Y` to `K × Y` along the action and along the projection are
isomorphic.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
theorem isEquivariant_quotientPullback {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism.{w} C) [IsCoherent F] (K : C) [GrpObj K] {Y : C} [ModObj K Y]
    (perv : ObjectProperty (F.D Y)) (M : F.QuotientSheaves K perv) :
    F.IsEquivariant γ[K, Y] ((quotientPullback F K perv).obj M) := by
  have h : fst K Y • snd K Y = γ[K, Y] := by
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  have h' : (fst K Y)⁻¹ • γ[K, Y] = snd K Y := by
    rw [← h, smul_smul, inv_mul_cancel, one_smul]
  have key (k : K ⊗ Y ⟶ K) (x : K ⊗ Y ⟶ Y) (hk : k = 1) (hx : k • x = x) :
      M.obj.hom k x x hx = 𝟙 _ := by
    subst hk
    exact M.obj.hom_one x hx
  exact ⟨{ hom := M.obj.hom (fst K Y)⁻¹ γ[K, Y] (snd K Y) h'
           inv := M.obj.hom (fst K Y) (snd K Y) γ[K, Y] h
           hom_inv_id := (M.obj.hom_comp _ _ _ _ _ _ _ (by rw [mul_inv_cancel, one_smul])).trans
             (key _ _ (mul_inv_cancel _) _)
           inv_hom_id := (M.obj.hom_comp _ _ _ _ _ _ _ (by rw [inv_mul_cancel, one_smul])).trans
             (key _ _ (inv_mul_cancel _) _) }⟩

section Free

attribute [local instance] ModObj.regular

/-- For `G` acting on itself by multiplication `G\G` is the point: for sheaves of `k`-modules on
discrete spaces, the sheaves on the quotient are the `k`-modules.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
theorem nonempty_module_equivalence (k G : Type u) [CommRing k] [Group G] :
    Nonempty (LargeModule k ≌
      (formalism k).QuotientSheaves (groupObj G).X (Y := (groupObj G).X) ⊤) :=
  ⟨(constSheaf k G).asEquivalence⟩

end Free

attribute [local instance] ModObj.trivialAction

/-- For sheaves of `k`-modules on discrete spaces, the sheaves on the quotient `G\pt` of the point
are the representations of `G`.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
theorem nonempty_rep_equivalence (k G : Type u) [CommRing k] [Group G] :
    Nonempty (Rep.{u} k G ≌ (formalism k).QuotientSheaves (groupObj G).X (Y := PUnit.{u + 1}) ⊤) :=
  ⟨(repFunctor k G).asEquivalence⟩

/-- The sign representation of the two-element group on `ℚ`. -/
def sign : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' u v := LinearMap.ext fun x => by simp [mul_assoc, mul_left_comm]

/-- The trivial and the sign representation of the two-element group are not isomorphic. -/
theorem isEmpty_trivial_iso_sign :
    IsEmpty (Rep.of (Representation.trivial ℚ ℤˣ ℚ) ≅ Rep.of sign) := by
  refine ⟨fun e => ?_⟩
  have h : (e.hom.hom (1 : ℚ) : ℚ) = -e.hom.hom (1 : ℚ) := by
    simpa [sign] using Rep.hom_comm_apply e.hom (-1) (1 : ℚ)
  have h₁ : e.inv.hom (e.hom.hom (1 : ℚ)) = (1 : ℚ) := Rep.inv_hom_apply _ _ e _
  rw [self_eq_neg.mp h, map_zero] at h₁
  exact zero_ne_one h₁

/-- Two sheaves on the quotient of the point by the two-element group with isomorphic pullbacks to
the point need not be isomorphic: the trivial and the sign representation. Catches a definition that
asks only for the existence of an isomorphism of the two pullbacks to `K × Y` and keeps all the
morphisms.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
theorem exists_quotientPullback_iso_not_iso :
    ∃ M N : (formalism ℚ).QuotientSheaves (groupObj ℤˣ).X (Y := PUnit.{1}) ⊤,
      Nonempty ((quotientPullback (formalism ℚ) (groupObj ℤˣ).X ⊤).obj M ≅
        (quotientPullback (formalism ℚ) (groupObj ℤˣ).X ⊤).obj N) ∧ IsEmpty (M ≅ N) :=
  ⟨(repFunctor ℚ ℤˣ).obj (Rep.of (Representation.trivial ℚ ℤˣ ℚ)),
    (repFunctor ℚ ℤˣ).obj (Rep.of sign), ⟨Iso.refl _⟩,
    ⟨fun e => isEmpty_trivial_iso_sign.false ((repFunctor ℚ ℤˣ).preimageIso e)⟩⟩

end ComplementaryLemmas.QuotientSheavesSanity

end
