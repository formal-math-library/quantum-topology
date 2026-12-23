/-
The rings beside the strands of the word give the invariant of the combinatorial 4-manifold.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Word
import Canon.Trisection.Dichromatic.Proofs.LevelValue
import Canon.Trisection.Proofs.ChainMail.Algebra.Functor
import Canon.Trisection.Proofs.Algebra.RepSetting

/-!
# The rings beside the strands

For a universal R-matrix `R` of a semisimple Hopf algebra `H` let `φ` be its morphism from the
double.  When the word of a combinatorial 4-manifold is a numbered diagram of the strands of the
triangles beside the rings of the tetrahedra, the rings in the Kirby colour beside the strands in
the weight of `φ` have as number `(dim H) ^ (2 n₃ + n₁ - n₀)` times the invariant of the manifold.

## Main results

* `HandleCalculus.ChainMail.qdim_eq_finrank`, `HandleCalculus.ChainMail.sphericalDim_eq_finrank`.
* `HandleCalculus.ChainMail.isModularCategory_double`: the representations of the double.
* `HandleCalculus.ChainMail.pairSum_word`: the number of the rings and strands.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open Canon (SimpleClass SpatialFramedLink qdim sphericalDim craneYetterInvariant endScalar)

namespace HandleCalculus.ChainMail

universe u t

section Dimensions

variable {k A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [IsSemisimpleRing A] {R : A ⊗[k] A}
  (hv : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R))

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k A] [IsSemisimpleRing A] in
/-- For the Drinfeld element as ribbon element every dimension is that of the vector space. -/
theorem qdim_eq_finrank [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))] (M : Hopf.FDRep k A) :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    qdim k M) = (Module.finrank k M.V : k) := by
  let _ : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  let _ := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  rw [qdim, ← Canon.catTrace_id, endScalar_catTrace_eq hv, Hopf.FDRep.id_val,
    LinearMap.trace_id]

omit [CharZero k] in
/-- The squares of the dimensions add up to the dimension of the algebra. -/
theorem sphericalDim_eq_finrank [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k A))]
    [Finite (SimpleClass (Hopf.FDRep k A))] :
    (letI : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    letI := abelianFDRep (k := k) (A := A)
    letI : RigidCategory (Hopf.FDRep k A) := Hopf.FDRep.rigidCategory
    sphericalDim k (Hopf.FDRep k A)) = (Module.finrank k A : k) := by
  let _ : BraidedCategory (Hopf.FDRep k A) := (Hopf.FDRep.ribbonCategory hv).1.1
  let _ := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  let := abelianFDRep (k := k) (A := A)
  let : RigidCategory (Hopf.FDRep k A) := Hopf.FDRep.rigidCategory
  let := Fintype.ofFinite (SimpleClass (Hopf.FDRep k A))
  let : Fintype (TensorCat.SimpleClass (Hopf.FDRep k A)) :=
    Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  rw [← Hopf.FDRep.sum_sq_finrank_simpleClass (k := k) (A := A), Nat.cast_sum]
  simp only [sphericalDim, qdim_eq_finrank hv, Nat.cast_pow]
  exact Fintype.sum_equiv TensorCat.otherSimpleClassEquiv _ _ fun s => by
    rw [TensorCat.out_otherSimpleClassEquiv]

end Dimensions

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]

/-- The representations of the double form a modular category. -/
theorem isModularCategory_double
    (hD : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H))) :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hD).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hD).1.2
      (Hopf.FDRep.ribbonCategory hD).2
    Canon.IsModularCategory ℂ (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hD).1.1
  exact TensorCat.IsModular.toOtherModular ℂ (θ := (Hopf.FDRep.ribbonCategory hD).1.2)
    (Hopf.FDRep.isModular_of_isFactorizable hD (Hopf.DrinfeldDouble.isFactorizable_rMatrix ℂ H)
      (finrank_ne_zero ℂ (Hopf.DrinfeldDouble ℂ H)))

/-- **The rings in the Kirby colour beside the strands of the word**, for the weight of the
morphism of `R` from the double. -/
theorem pairSum_word {R : H ⊗[ℂ] H} (hR : Hopf.IsUniversalRMatrix ℂ R)
    (hv : Hopf.IsRibbonElement ℂ R (Hopf.drinfeldElement ℂ R))
    (hD : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] H)
    (hφ : ∀ (l : Module.Dual ℂ H) (h : H),
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H l * Hopf.DrinfeldDouble.inrBialgHom ℂ H h) =
        TensorProduct.lid ℂ H (l.rTensor H R) * h)
    (hK : Hopf.IsPivotalElem ℂ (1 : H))
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))]
    [Finite (SimpleClass (Hopf.FDRep ℂ H))]
    {V : Type t} [DecidableEq V] [Fintype V] (M : Canon.OrientedCombinatorialFourManifold V)
    {F K : SpatialFramedLink} (h : K.IsApart F) (eK : M.Simplex 2 ≃ Fin K.numComponents)
    (eF : M.Simplex 3 ≃ Fin F.numComponents)
    (hd : Canon.SlicedTangle.IsNumberedDiagram (F := K.join F h)
      (Canon.CraneYetter.word M (fun σ => Fin.castAdd F.numComponents (eK σ))
        (fun τ => Fin.natAdd K.numComponents (eF τ)))) :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hD).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hD).1.2
      (Hopf.FDRep.ribbonCategory hD).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI := abelianFDRep (k := ℂ) (A := H)
    letI : RigidCategory (Hopf.FDRep ℂ H) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := isFusionCategory_fdRep (k := ℂ) (A := H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := H)
    ∀ [NeZero (sphericalDim ℂ (Hopf.FDRep ℂ H))],
      pairSum ℂ F K (fun _ => restrictWeight φ hK) =
        ((Module.finrank ℂ H : ℂ) ^ 2) ^ Fintype.card (M.Simplex 3) *
          (Module.finrank ℂ H : ℂ) ^
            ((Fintype.card (M.Simplex 1) : ℤ) - Fintype.card (M.Simplex 0)) *
          craneYetterInvariant ℂ (Hopf.FDRep ℂ H) M := by
  classical
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hD).1.1
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hD).1.2
    (Hopf.FDRep.ribbonCategory hD).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let := abelianFDRep (k := ℂ) (A := H)
  let : RigidCategory (Hopf.FDRep ℂ H) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ H) := (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := isFusionCategory_fdRep (k := ℂ) (A := H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := H)
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := H)
  intro _
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := isModularCategory_double hD
  let := Fintype.ofFinite (SimpleClass (Hopf.FDRep ℂ H))
  obtain ⟨hsurj, hmap⟩ := surjective_and_map_rMatrix hR φ hφ
  have := additive_restrict φ
  have := linear_restrict φ
  have := full_restrict φ hsurj
  have := faithful_restrict φ
  let : PivotalCategoryB (Hopf.FDRep ℂ H) := Hopf.FDRep.pivotalCategory hK
  rw [Inclusion.pairSum_word _ (isRibbonFunctor_restrict φ hD hv hmap) M (fun a => ?_) h eK eF hd]
  · rw [sphericalDim_eq_finrank hD, sphericalDim_eq_finrank hv, Hopf.DrinfeldDouble.finrank_eq_sq,
      Nat.cast_pow]
  · refine (imageKirbyColour_eq_sum ℂ _ a).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Hopf.FDRep.scalarDim_one (Hopf.isInvolutory_of_isSemisimpleRing ℂ H), qdim_eq_finrank hv]

end HandleCalculus.ChainMail

end
