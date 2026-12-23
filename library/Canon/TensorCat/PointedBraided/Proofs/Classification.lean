import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Realisation
import Canon.Lemmas.TensorCat.PointedBraided.SkeletalModels
import Canon.TensorCat.PointedBraided.Statements

/-!
# Classification of pointed braided fusion categories with a given group of simple objects
-/

universe w v u x

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology AbelianCocycleCategory

/-- Two abelian 3-cocycles have the same class in `H³_ab` exactly when they differ by the
coboundary of a 2-cochain, in the relabelling form used by the skeletal models. -/
theorem AbelianCocycleCategory.mk_eq_mk_iff_exists_cochain {G A : Type*} [CommGroup G]
    [CommGroup A] (ζ ζ' : mulAbelianCocycles₃ G A) :
    (QuotientGroup.mk ζ : mulAbelianCohomology₃ G A) = QuotientGroup.mk ζ' ↔
      ∃ ψ : G → G → A,
        (∀ a b c, ζ'.1.1 a b c * ψ b c * ψ a (b * c) = ζ.1.1 a b c * ψ a b * ψ (a * b) c) ∧
        ∀ a b, ψ a b * ζ.1.2 a b = ζ'.1.2 a b * ψ b a := by
  rw [QuotientGroup.eq, mulAbelianCoboundaries₃, MonoidHom.mem_range]
  constructor
  · rintro ⟨κ, hκ⟩
    have e : ζ' = ζ * mulAbelianCoboundary₃ κ := by rw [hκ, mul_inv_cancel_left]
    subst e
    refine ⟨fun a b => (κ a b)⁻¹, fun a b c => ?_, fun a b => ?_⟩ <;>
    · apply Additive.ofMul.injective
      simp only [mulAbelianCoboundary₃, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul,
        Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, ofMul_mul, ofMul_div, ofMul_inv]
      abel
  · rintro ⟨ψ, hω, hc⟩
    refine ⟨fun a b => (ψ a b)⁻¹, Subtype.ext (Prod.ext (funext fun a => funext fun b =>
      funext fun c => ?_) (funext fun a => funext fun b => ?_))⟩ <;>
      apply Additive.ofMul.injective
    · have e := congrArg Additive.ofMul (hω a b c)
      simp only [mulAbelianCoboundary₃, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul,
        Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply, ofMul_mul,
        ofMul_div, ofMul_inv] at e ⊢
      linear_combination (norm := abel) -e
    · have e := congrArg Additive.ofMul (hc a b)
      simp only [mulAbelianCoboundary₃, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul,
        Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, ofMul_mul,
        ofMul_div, ofMul_inv] at e ⊢
      linear_combination (norm := abel) e

/-- Pointed braided fusion categories over an algebraically closed field with a given finite
group of simple objects are classified by the third abelian cohomology group.

Route: EGNO Exercise 8.4.8. That every abelian 3-cocycle gives a fusion category with group of
simple objects `G` is `TensorCat.VecG.isFusion` and `TensorCat.VecG.isGroupOfSimples_single`;
Exercise 8.4.5, its self-braiding scalars, is `TensorCat.VecG.braiding_single_self`. That every
category occurs is `TensorCat.IsGroupOfSimples.exists_isBraidedEquivalence_to_vecG`: chosen fusion
isomorphisms give scalars `(ω, c)`, which satisfy the hexagon equations because the functor of the
group family is faithful and carries `c` to the braiding. That equivalences fixing the classes are
cohomologies is `TensorCat.VecG.exists_isBraidedEquivalence_fix_iff`. Departure from Exercise 8.4.6:
the cochain of such an equivalence is not read off its tensorator; the equivalence keeps the
self-braiding scalars (`TensorCat.IsBraidedEquivalence.exists_mulEquiv_braiding_self`), and cocycles
with the same diagonal are cohomologous by the injectivity half of the theorem of Eilenberg and Mac
Lane (`groupCohomology.mulAbelianCocycles₃.exists_cochain_of_diag_eq`).  Forgetting the
identification, an equivalence gives an automorphism of `G` keeping these scalars, and the same
injectivity gives the orbit statement; its converse is
`TensorCat.VecG.isBraidedEquivalent_of_diag_eq`. -/
theorem pointedBraidedFusion_classified_by_abelianCohomology_proved (k : Type w) [Field k]
    [IsAlgClosed k] (G : Type x) [CommGroup G] [Finite G] :
    (∀ ζ : mulAbelianCocycles₃ G kˣ,
      IsFusion k (AbelianCocycleCategory k ζ) ∧ IsGroupOfSimples fun g : G => delta ζ g) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (φ : G → C), IsFusion k C → IsGroupOfSimples φ →
      ∃ (ζ : mulAbelianCocycles₃ G kˣ) (F : C ⥤ AbelianCocycleCategory k ζ)
        (_ : F.Braided), IsBraidedEquivalence k F ∧
          ∀ g, Nonempty (F.obj (φ g) ≅ delta ζ g)) ∧
    (∀ ζ ζ' : mulAbelianCocycles₃ G kˣ,
      (∃ (F : AbelianCocycleCategory k ζ ⥤ AbelianCocycleCategory k ζ') (_ : F.Braided),
          IsBraidedEquivalence k F ∧ ∀ g, Nonempty (F.obj (delta ζ g) ≅ delta ζ' g)) ↔
        Eq (α := mulAbelianCohomology₃ G kˣ) (QuotientGroup.mk ζ) (QuotientGroup.mk ζ')) ∧
    ∀ ζ ζ' : mulAbelianCocycles₃ G kˣ,
      IsBraidedEquivalent k (AbelianCocycleCategory k ζ) (AbelianCocycleCategory k ζ') ↔
        ∃ f : MulAut G, mulAbelianCohomology₃.comap f.toMonoidHom (QuotientGroup.mk ζ') =
          (QuotientGroup.mk ζ : mulAbelianCohomology₃ G kˣ) := by
  refine ⟨fun ζ => ⟨VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle ζ),
    VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ)⟩, ?_, fun ζ ζ' => ?_,
    fun ζ ζ' => ⟨fun ⟨F, hB, hF⟩ => ?_, fun ⟨f, he⟩ => ?_⟩⟩
  · intro C _ _ _ _ _ φ hF hφ
    exact hφ.exists_isBraidedEquivalence_to_vecG
  · exact (VecG.exists_isBraidedEquivalence_fix_iff ζ ζ').trans
      (mk_eq_mk_iff_exists_cochain ζ ζ').symm
  · obtain ⟨e, -, he⟩ := IsBraidedEquivalence.exists_mulEquiv_braiding_self (F := F) hF
      (VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ'))
      (q := fun g => ζ.1.2 g g) (r := fun g => ζ'.1.2 g g)
      (VecG.braiding_single_self ζ) (VecG.braiding_single_self ζ')
    exact ⟨e, Eq.symm ((mk_eq_mk_iff_exists_cochain ζ
      (mulAbelianCocycles₃.comap e.toMonoidHom ζ')).2
        (mulAbelianCocycles₃.exists_cochain_of_diag_eq fun g => (he g).symm))⟩
  · obtain ⟨ψ, -, hψc⟩ := (mk_eq_mk_iff_exists_cochain ζ
      (mulAbelianCocycles₃.comap f.toMonoidHom ζ')).1 he.symm
    refine VecG.isBraidedEquivalent_of_diag_eq f fun g => ?_
    exact (mul_left_cancel ((hψc g g).trans (mul_comm _ _))).symm

end TensorCat
