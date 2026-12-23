/-
The Galois conjugates of the Fibonacci category.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Models.Published5.ScalarMap
import Canon.Published5.GaloisConjugate
import Canon.TensorCat.BraidedEquivalence
import Canon.YangLee.Category

/-!
# The Galois conjugates of the Fibonacci category

`YangLee.FibonacciConjugate σ` is given by the images under `σ` of the structure constants of the
Fibonacci category.  An automorphism `σ` of the complex numbers, applied to the entries of all
matrices, is a braided equivalence between the two categories which takes the multiple of a morphism
by `a` to its multiple by `σ a`.  So `YangLee.FibonacciConjugate σ` is the Galois conjugate.

## Main results

* `YangLee.FibonacciConjugate.exists_semilinear_equivalence`
* `YangLee.FibonacciConjugate.isBraidedEquivalent_galoisConjugate`
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl FSymbol.Fibonacci Published5

universe w v u v₂ u₂

noncomputable section

namespace YangLee.FibonacciConjugate

/-- **Conjugation by an automorphism** `σ` of the complex numbers is a braided equivalence that
takes the multiple of a morphism by `a` to its multiple by `σ a`. -/
theorem exists_semilinear_equivalence (σ : ℂ ≃+* ℂ) (τ : ℂ →+* ℂ) :
    ∃ (F : (FibonacciConjugate τ).Obj ⥤ (FibonacciConjugate ((σ : ℂ →+* ℂ).comp τ)).Obj)
      (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧
        ∀ (a : ℂ) {X Y : (FibonacciConjugate τ).Obj} (f : X ⟶ Y),
          F.map (a • f) = σ a • F.map f := by
  have hF (a b : ℂ) (s t u v x y : Fin 2) : σ (fSymbol a b s t u v x y) =
      fSymbol (σ a) (σ b) s t u v x y := by
    rw [fSymbol, fSymbol]
    split_ifs <;> simp
  have hR (a b : ℂ) (s t u : Fin 2) : σ (rSymbol a b s t u) = rSymbol (σ a) (σ b) s t u := by
    rw [rSymbol, rSymbol]
    split_ifs <;> simp
  have hb (X Y : FusionMat.Obj ℂ (Fin 2)) : 𝟙 _ ≫ scalarHom (σ : ℂ →+* ℂ)
      (FusionMat.braidHom symmFusion (rSymbol (τ zeta ^ 6) (τ zeta ^ 3)) X Y) =
        FusionMat.braidHom symmFusion (rSymbol (σ (τ zeta) ^ 6) (σ (τ zeta) ^ 3)) X Y ≫ 𝟙 _ := by
    rw [Category.id_comp, Category.comp_id, scalarHom_braidHom]
    simp only [RingEquiv.coe_toRingHom, hR, map_pow]
  let F : (FibonacciConjugate τ).Obj ⥤ (FibonacciConjugate ((σ : ℂ →+* ℂ).comp τ)).Obj :=
    scalarMap (σ : ℂ →+* ℂ)
  let m : F.Monoidal := scalarMapMonoidal (σ : ℂ →+* ℂ) (coherent_conjugate τ)
    (coherent_conjugate ((σ : ℂ →+* ℂ).comp τ)) fun s t u v x y => hF _ _ s t u v x y
  refine ⟨F, { m with braided := hb }, ⟨⟨fun {_ _ f g} h => ?_⟩, ⟨fun f =>
    ⟨scalarHom (σ.symm : ℂ →+* ℂ) f, ?_⟩⟩, ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩⟩, ⟨fun {_ _ f g} => ?_⟩,
    fun a {X Y} f => ?_⟩
  · exact FusionMat.hom_ext fun i j => σ.injective (congrArg (fun m => m.1 i j) h)
  · exact FusionMat.hom_ext fun i j => σ.apply_symm_apply (f.1 i j)
  · exact FusionMat.hom_ext fun i j => map_add σ (f.1 i j) (g.1 i j)
  · exact FusionMat.hom_ext fun i j => map_mul σ a (f.1 i j)

/-- A braided linear category with a semilinear braided equivalence from a braided categorification
is its Galois conjugate. -/
theorem isBraidedEquivalent_of_semilinear {A : Type w} [Ring A] {B : Set A}
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (σ : ℂ ≃+* ℂ) {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] (F : 𝒞.C ⥤ D)
    [hb : F.Braided] [he : F.IsEquivalence] [ha : F.Additive]
    (hF : ∀ (a : ℂ) {X Y : 𝒞.C} (f : X ⟶ Y), F.map (a • f) = σ a • F.map f) :
    IsBraidedEquivalent ℂ (galoisConjugate σ 𝒞).C D := by
  let G : (galoisConjugate σ 𝒞).C ⥤ D := F
  have : G.Braided := hb
  have : G.IsEquivalence := he
  have : G.Additive := ha
  have : G.Linear ℂ := ⟨fun {X Y} f a => (hF (σ.symm a) f).trans
    (congrArg (· • F.map f) (σ.apply_symm_apply a))⟩
  exact ⟨G, inferInstance, IsTensorFunctor.of_isEquivalence G, inferInstance⟩

/-- **The library's category is the Galois conjugate**: for every braided categorification of a ring
that is the Fibonacci category, the conjugate by an automorphism `σ` of the complex numbers is
`YangLee.FibonacciConjugate σ`, up to braided equivalence. -/
theorem isBraidedEquivalent_galoisConjugate {A : Type w} [Ring A] {B : Set A}
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    (h : IsBraidedEquivalent ℂ 𝒞.C (FibonacciConjugate (RingHom.id ℂ)).Obj) (σ : ℂ ≃+* ℂ) :
    IsBraidedEquivalent ℂ (galoisConjugate σ 𝒞).C (FibonacciConjugate (σ : ℂ →+* ℂ)).Obj := by
  obtain ⟨G, hG, ⟨hGa, hGl, -⟩, hGe⟩ := h
  obtain ⟨F, hF, hFe, hFa, hFs⟩ := exists_semilinear_equivalence σ (RingHom.id ℂ)
  have h := isBraidedEquivalent_of_semilinear 𝒞 σ (G ⋙ F) fun a X Y f => by
    rw [Functor.comp_map, Functor.comp_map, Functor.map_smul, hFs]
  rwa [RingHom.comp_id] at h

end YangLee.FibonacciConjugate
