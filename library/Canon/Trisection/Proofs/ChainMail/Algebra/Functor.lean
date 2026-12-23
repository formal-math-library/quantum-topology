/-
Restriction along a surjection of quasitriangular Hopf algebras as a full inclusion.
-/
import Canon.Bridge.Proofs.CraneYetter.Category
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.HandleCalculus.CCC.AlgebraLegExpansion
import Canon.Lemmas.HandleCalculus.CraneYetter.TraceScalar
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Other.Proofs.Category.Ribbon.Functor

/-!
# Restriction as a full ribbon inclusion

Let `φ : A → B` be a surjective morphism of Hopf algebras with `(φ ⊗ φ) R_A = R_B`, both
R-matrices having their Drinfeld elements as ribbon elements.  Restriction along `φ` is fully
faithful and carries braidings to braidings and twists to twists.

## Main results

* `HandleCalculus.ChainMail.full_restrict`, `HandleCalculus.ChainMail.linear_restrict`.
* `HandleCalculus.ChainMail.isRibbonFunctor_restrict`: the braidings and the twists.
* `HandleCalculus.ChainMail.surjective_and_map_rMatrix`: the morphism of an R-matrix from the
  double.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HandleCalculus.ChainMail

universe u

variable {k : Type u} [Field k] {A B : Type u} [Ring A] [HopfAlgebra k A] [Ring B]
  [HopfAlgebra k B] (φ : A →ₐc[k] B)

/-- Restriction along a surjection is full. -/
theorem full_restrict (hφ : Function.Surjective φ) :
    (Hopf.FDRep.restrict (φ : A →ₐ[k] B)).Full :=
  ⟨fun f => ⟨⟨f.1, fun b => by
    obtain ⟨a, rfl⟩ := hφ b
    exact f.2 a⟩, rfl⟩⟩

/-- Restriction is faithful. -/
theorem faithful_restrict : (Hopf.FDRep.restrict (φ : A →ₐ[k] B)).Faithful :=
  ⟨fun h => Hopf.FDRep.hom_ext (congrArg (fun f => f.1) h)⟩

/-- Restriction is additive. -/
theorem additive_restrict : (Hopf.FDRep.restrict (φ : A →ₐ[k] B)).Additive :=
  ⟨rfl⟩

/-- Restriction is linear. -/
theorem linear_restrict : (Hopf.FDRep.restrict (φ : A →ₐ[k] B)).Linear k :=
  ⟨fun _ _ => rfl⟩

/-- A morphism of Hopf algebras takes Drinfeld elements to Drinfeld elements. -/
theorem map_drinfeldElement (T : A ⊗[k] A) :
    φ (Hopf.drinfeldElement k T) =
      Hopf.drinfeldElement k (TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) T) := by
  induction T with
  | zero => simp [Hopf.drinfeldElement]
  | tmul a b => simp [Hopf.drinfeldElement, Hopf.bialgHom_antipode]
  | add s t hs ht =>
    simp only [Hopf.drinfeldElement, map_add] at hs ht ⊢
    rw [hs, ht]

section Setting

variable {RA : A ⊗[k] A} {RB : B ⊗[k] B}
  (hA : Hopf.IsRibbonElement k RA (Hopf.drinfeldElement k RA))
  (hB : Hopf.IsRibbonElement k RB (Hopf.drinfeldElement k RB))
  (hR : TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) RA = RB)

include hR in
/-- The braidings of the restrictions have the linear maps of the braidings. -/
theorem braiding_restrict (X Y : Hopf.FDRep k B) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hA).1.1
    (β_ ((Hopf.FDRep.restrict (φ : A →ₐ[k] B)).obj X)
      ((Hopf.FDRep.restrict (φ : A →ₐ[k] B)).obj Y)).hom.1) =
    (letI : BraidedCategory (Hopf.FDRep k B) := (Hopf.FDRep.ribbonCategory hB).1.1
    (β_ X Y).hom.1) := by
  have key : ∀ T : A ⊗[k] A,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (X.ρ.comp (φ : A →ₐ[k] B)) (Y.ρ.comp (φ : A →ₐ[k] B)) T) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map X.ρ Y.ρ
            (TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) T)) := fun T => by
    induction T with
    | zero => simp
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  show (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ _ =
    (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ _
  refine congrArg _ ((key RA).trans ?_)
  rw [hR]
  rfl

include hR in
/-- **Restriction is a ribbon functor**: it carries braidings to braidings and twists to
twists. -/
theorem isRibbonFunctor_restrict :
    letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hA).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hA).1.2
      (Hopf.FDRep.ribbonCategory hA).2
    letI : BraidedCategory (Hopf.FDRep k B) := (Hopf.FDRep.ribbonCategory hB).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hB).1.2
      (Hopf.FDRep.ribbonCategory hB).2
    Canon.IsRibbonFunctor (Hopf.FDRep.restrict (φ : A →ₐ[k] B)) := by
  let _ : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hA).1.1
  let _ := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hA).1.2
    (Hopf.FDRep.ribbonCategory hA).2
  let _ : BraidedCategory (Hopf.FDRep k B) := (Hopf.FDRep.ribbonCategory hB).1.1
  let _ := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hB).1.2
    (Hopf.FDRep.ribbonCategory hB).2
  refine ⟨fun X Y => Hopf.FDRep.hom_ext (braiding_restrict φ hA hB hR X Y).symm,
    fun X => Hopf.FDRep.hom_ext ?_⟩
  show X.ρ (Ring.inverse (Hopf.drinfeldElement k RB)) =
    X.ρ (φ (Ring.inverse (Hopf.drinfeldElement k RA)))
  congr 1
  obtain ⟨v, hv⟩ := hA.isUnit_ribbon
  rw [← hR, ← map_drinfeldElement φ RA, ← hv, Ring.inverse_unit]
  exact Ring.inverse_unit (Units.map (φ : A →* B) v)

variable [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]

/-- The scalar of the trace in the other part of the library is the linear trace. -/
theorem endScalar_catTrace_eq {M : Hopf.FDRep k A} (f : M ⟶ M) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hA).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hA).1.2
      (Hopf.FDRep.ribbonCategory hA).2
    Canon.endScalar k (Canon.catTrace f)) = LinearMap.trace k M.V f.1 := by
  let _ : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hA).1.1
  let _ := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hA).1.2
    (Hopf.FDRep.ribbonCategory hA).2
  rw [CraneYetter.Bridge.catTrace_eq_ribbonTrace (θ := (Hopf.FDRep.ribbonCategory hA).1.2)
    (fun _ => rfl), TensorCat.otherEndScalar_eq k, StateSumTensor.endScalar_ribbonTrace hA]

end Setting

section Double

variable {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] {R : H ⊗[k] H}
  (hR : Hopf.IsUniversalRMatrix k R) (φ : Hopf.DrinfeldDouble k H →ₐc[k] H)
  (hφ : ∀ (l : Module.Dual k H) (h : H),
    φ (Hopf.DrinfeldDouble.dualInclusion k H l * Hopf.DrinfeldDouble.inrBialgHom k H h) =
      TensorProduct.lid k H (l.rTensor H R) * h)

include hR hφ in
/-- The morphism of `R` from the double is the identity on `H`, so surjective, and takes the
R-matrix of the double to `R`. -/
theorem surjective_and_map_rMatrix : Function.Surjective φ ∧
    TensorProduct.map (φ : Hopf.DrinfeldDouble k H →ₗ[k] H) (φ : Hopf.DrinfeldDouble k H →ₗ[k] H)
      (Hopf.DrinfeldDouble.rMatrix k H) = R := by
  have h1 : ∀ l, φ (Hopf.DrinfeldDouble.inl k H ((Hopf.Dual.linearEquiv k H).symm l)) =
      TensorProduct.lid k H (l.rTensor H R) := fun l => by
    have h := hφ l 1
    rw [map_one, mul_one, mul_one] at h
    exact h
  have h2 : ∀ x, φ (Hopf.DrinfeldDouble.inr k H x) = x := fun x => by
    have h := hφ (Coalgebra.counit (R := k) (A := H)) x
    rw [hR.lid_counit_rTensor, one_mul, map_mul] at h
    refine Eq.trans ?_ h
    conv_lhs => rw [← one_mul (φ _)]
    exact congrArg (· * _) (map_one φ).symm
  refine ⟨fun x => ⟨_, h2 x⟩, ?_⟩
  classical
  let b := Module.finBasis k H
  rw [Hopf.DrinfeldDouble.rMatrix_eq_sum k H b, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_basis_tmul_lid_rTensor b R)
  exact (TensorProduct.map_tmul _ _ _ _).trans
    (congrArg₂ (fun x y => x ⊗ₜ[k] y) (h2 _) (h1 _))

end Double

end HandleCalculus.ChainMail

end
