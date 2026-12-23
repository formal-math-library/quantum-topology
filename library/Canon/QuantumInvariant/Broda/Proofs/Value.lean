import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Modular.ConformedTrivialCentre
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BrodaValue
import Canon.QuantumInvariant.Broda
import Canon.TensorCat.Centralizer
import Canon.TensorCat.SemisimpleSpherical

/-!
# Broda's number of a closed braid in a category with trivial centre

If surgery on the framed closure of a braid word gives what surgery on a zero-framed unlink gives,
as for every presentation of a closed 4-manifold, then the nullity of the linking matrix is the
number of circles of the unlink, and Broda's number of the word is the power of the central
charge by the signature of the linking matrix.

## Main results

* `Braid.nullity_eq_linkingNullity`, `Braid.signature_eq_sigmaPos_sub_sigmaNeg`: the linking
  matrix of a word and of a framed closure of its braid.
* `Braid.nullity_eq_numComponents`: the nullity is the number of circles of the unlink.
* `Broda.value_eq_zpow_signature`: the value of such a word.
-/

universe w v u

open scoped Manifold
open Metric

noncomputable section

namespace Braid

open Canon.BraidGroup (ofWord)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {F : Canon.SpatialFramedLink}

/-- A framed closure of the braid of a word, seen in the 3-sphere, is a framed closure of the word,
with the linking matrix of the link. -/
theorem exists_isFramedClosure_linkingMatrix_eq
    (hF : Canon.BraidGroup.IsFramedClosure (ofWord w) F) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents)
      (e : Fin F.numComponents → ReshetikhinTuraev.Component w),
      IsFramedClosure w L e ∧ L.toLink.linkingMatrix L.framing = F.linkingMatrix := by
  obtain ⟨g, hg⟩ := Canon.BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.1 hF
  obtain ⟨e, he, -⟩ := exists_isFramedClosure_of_isLabelledClosure
    (L := ⟨(Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)).toSphere, fun i => F.framingNumber i⟩)
    hg (Equiv.refl (Fin F.numComponents)) (Knot.Link.IsotopicB.refl _) (fun _ => rfl)
  exact ⟨_, e, he, (Knot.Link.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl _)).trans
    (Matrix.submatrix_id_id _)⟩

/-- The nullity of the linking matrix of a word is that of every framed closure of its braid. -/
theorem nullity_eq_linkingNullity (hF : Canon.BraidGroup.IsFramedClosure (ofWord w) F) :
    Broda.IsInvariant.nullity w = F.linkingNullity := by
  obtain ⟨L, e, he, hmat⟩ := exists_isFramedClosure_linkingMatrix_eq hF
  let E := Equiv.ofBijective e he.bijective
  have h : F.linkingMatrix.map (Int.cast : ℤ → ℚ) =
      ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℚ)).submatrix E E := by
    ext a b
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rw [← hmat, he.linkingMatrix_apply a b]
    rfl
  rw [Broda.IsInvariant.nullity, Canon.SpatialFramedLink.linkingNullity, h, Matrix.rank_submatrix,
    ← Fintype.card_congr E, Fintype.card_fin]

/-- The signature of a word is that of the linking matrix of every framed closure of its braid. -/
theorem signature_eq_sigmaPos_sub_sigmaNeg (hF : Canon.BraidGroup.IsFramedClosure (ofWord w) F) :
    ReshetikhinTuraev.braidClosureValue.signature w = (F.sigmaPos : ℤ) - F.sigmaNeg := by
  obtain ⟨L, e, he, hmat⟩ := exists_isFramedClosure_linkingMatrix_eq hF
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
    (F.linkingMatrix.map (Int.cast : ℤ → ℝ)) (F.isSymm_linkingMatrix.map _)
  rw [ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature,
    he.posInertia_linkingMatrix, he.negInertia_linkingMatrix, hmat]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) hp hn

/-- If surgery on a framed closure of the braid of a word gives what surgery on a zero-framed
unlink gives, the nullity of the linking matrix of the word is the number of circles of the
unlink. -/
theorem nullity_eq_numComponents {U : Canon.SpatialFramedLink} {N : Canon.ClosedOrientedManifold 3}
    (hF : Canon.BraidGroup.IsFramedClosure (ofWord w) F)
    (hU : U.toLink = Canon.Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hFN : F.IsSurgeryPresentation N.orientation) (hUN : U.IsSurgeryPresentation N.orientation) :
    (Broda.IsInvariant.nullity w : ℤ) = U.numComponents := by
  have hM : U.linkingMatrix = 0 :=
    Canon.SpatialFramedLink.linkingMatrix_eq_zero_of_numCrossings_eq_zero
      (Canon.SpatialFramedLink.representsFramed_circles_of_toLink_eq_unlink hU hU0) rfl
  have h1 := Canon.ClosedOrientedManifold.IsPresentedBy.nullity_eq (M := N)
    ⟨N, hFN, Canon.AreOrientedHomeomorphic.refl _⟩ ⟨N, hUN, Canon.AreOrientedHomeomorphic.refl _⟩
  have h2 := Canon.SpatialFramedLink.linkingNullity_eq U
  have h3 : U.linkingNullity = U.numComponents := by
    simp [Canon.SpatialFramedLink.linkingNullity, hM]
  rw [nullity_eq_linkingNullity hF, Canon.SpatialFramedLink.linkingNullity_eq]
  simp only [Canon.SpatialFramedLink.sigmaPos, Canon.SpatialFramedLink.sigmaNeg] at h2 ⊢
  omega

end Braid

namespace Broda

open CategoryTheory MonoidalCategory Limits TensorCat

/-- Let `C` have trivial centre, `x ^ 2 = a₊ a₋` and `x y = a₊`.  If surgery on a framed closure
of the braid of a word gives what surgery on a zero-framed unlink gives, the value of the word is
`y` to the power of the signature of its linking matrix. -/
theorem value_eq_zpow_signature {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [R : RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C)
    [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out] {x y : k}
    (hx : x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1)) (hy : x * y = gaussSum k θ 1)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {F U : Canon.SpatialFramedLink}
    {N : Canon.ClosedOrientedManifold 3}
    (hF : Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) F)
    (hU : U.toLink = Canon.Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hFN : F.IsSurgeryPresentation N.orientation) (hUN : U.IsSurgeryPresentation N.orientation) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w =
      y ^ ReshetikhinTuraev.braidClosureValue.signature w := by
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := toOtherRibbonCategory θ hC.2
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (hS s.rep inferInstance)
  have hZ' : Canon.HasTrivialMuegerCentre C := hZ
  have : Canon.IsModularCategory k C :=
    ⟨Canon.isUnit_sMatrix_of_hasTrivialMuegerCentre k C hZ'⟩
  have hdim := otherSphericalDim_eq k hC.2 hC
  have hp := Canon.sphericalDim_eq_gaussSum_mul_gaussSumInv k C hZ'
  rw [hdim, otherGaussSum_eq k hC.2 hC, otherGaussSumInv_eq k hC.2 hC] at hp
  have hD : x ^ 2 = Canon.sphericalDim k C := hx.trans (hp.symm.trans hdim.symm)
  have hx0 : x ≠ 0 := fun h0 =>
    Canon.sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C) (by rw [← hD, h0]; simp)
  have hy' : y = Canon.gaussSum k C / x := by
    rw [eq_div_iff hx0, mul_comm, hy, otherGaussSum_eq k hC.2 hC]
  obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
  rw [Braid.signature_eq_sigmaPos_sub_sigmaNeg hF, hy', ← Canon.brodaFormula_eq_zpow_signature hD hU
    hU0 hFN hUN hd.isComponentLabelled hd.representsFramed, IsInvariant.value, Canon.brodaFormula,
    Braid.nullity_eq_linkingNullity hF, ReshetikhinTuraev.card_component_eq_numComponents w hF,
    ReshetikhinTuraev.kirbySum_eq_colouringSum k θ (fun _ => rfl) (fun a : SimpleClass C => a.out)
      otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) w hF d hd.isComponentLabelled
      hd.representsFramed, hdim]

end Broda

end
