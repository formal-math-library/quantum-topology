import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionTrivialCentre
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Counts
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Presents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Formula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.SurgeryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.WordSignature
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The state sum from surgery on the word

If the word of a combinatorial 4-manifold is drawn by a link whose surgery is glued from one more
three-sphere than there are vertices, along as many pairs of discs as there are edges and
4-simplices, then the weighted sum of the word makes the state sum `ξ ^ σ D ^ χ`.

## Main results

* `Canon.CraneYetter.craneYetterInvariant_eq_of_isGlued`
* `Canon.CraneYetter.craneYetterInvariant_eq_of_starPicture`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  [NeZero (sphericalDim k C)]

/-- The state sum of a combinatorial 4-manifold whose word presents spheres glued along a connected
graph with the counts of vertices, edges and 4-simplices. -/
theorem craneYetterInvariant_eq_of_isGlued (hC : HasTrivialMuegerCentre C) {D : k}
    (hD : D ^ 2 = sphericalDim k C) {V : Type} [DecidableEq V] [Fintype V]
    (W : OrientedCombinatorialFourManifold V) {m : ℕ} (e : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin m)
    {L : SpatialFramedLink}
    (hrep : (word W (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L)
    {ι σ : Type} [Finite ι] [Finite σ] (G : SphereGluingData ι σ)
    (hι : Nat.card ι = Fintype.card (W.Simplex 0) + 1)
    (hσ : Nat.card σ = Fintype.card (W.Simplex 1) + Fintype.card (W.Simplex 4))
    (hS : ∀ a, AreOrientedHomeomorphic (G.part a).orientation (ManifoldOrientation.sphere 3))
    (hG : G.IsConnected) {N : ClosedOrientedManifold 3}
    (hL : L.IsSurgeryPresentation N.orientation) (hN : G.IsGlued N) :
    craneYetterInvariant k C W = (gaussSum k C / D) ^ W.signature *
      D ^ eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex) := by
  have : IsModularCategory k C :=
    { isUnit_sMatrix := fun {_} => isUnit_sMatrix_of_hasTrivialMuegerCentre k C hC }
  have : Nonempty ι := (Nat.card_pos_iff.1 (hι ▸ Nat.succ_pos _)).1
  have hb : Function.Bijective (Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr]
    exact e.bijective
  have hd := isComponentLabelled_word W e
  have := Fintype.ofFinite (SimpleClass C)
  have hsum := colouringSum_word (k := k) (C := C) W _ _ hb hd
  have h := Modular.colouringSum_eq_of_isGlued_spheres hD hd hrep G hS hG hL hN
  rw [hsum, sigmaPos_sub_sigmaNeg_word W _ _ hb.injective hd hrep, ← hD] at h
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC
    (by rw [← hD, h0, zero_pow two_ne_zero])
  have hm : m = Fintype.card (W.Simplex 2) + Fintype.card (W.Simplex 3) := by
    rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin]
  rw [hι, hσ, hm, ← zpow_natCast D 2, ← zpow_mul, mul_comm,
    ← eq_div_iff (zpow_ne_zero _ hD0), mul_div_assoc, ← zpow_sub₀ hD0] at h
  rw [h, W.eulerCharacteristic_eq]
  congr 2
  push_cast
  ring

/-- The state sum of a combinatorial 4-manifold with a level set pictured in stars along the link
of its word. -/
theorem craneYetterInvariant_eq_of_starPicture (hC : HasTrivialMuegerCentre C) {D : k}
    (hD : D ^ 2 = sphericalDim k C) {V : Type} [DecidableEq V] [Fintype V]
    (W : OrientedCombinatorialFourManifold V) {m : ℕ} (e : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin m)
    {L : SpatialFramedLink}
    (hrep : (word W (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L)
    {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {κ τ : Type} [Finite κ] [Finite τ]
    {A : ArchSystem L.toLink κ} (hA : L.toLink.HasTubeFramings A.tube L.framingNumber)
    (P : StarPicture A (W.Simplex 4) τ (levelSet W.toAbstractSimplicialComplex c))
    (hcarried : ∀ t, ∀ y ∈ P.region t, ∀ v ∉ t.vertices, y.1 v = 0) :
    craneYetterInvariant k C W = (gaussSum k C / D) ^ W.signature *
      D ^ eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex) := by
  obtain ⟨N, ψ, σ, g⟩ := hA.1.exists_isSurgeryGluing
  obtain ⟨G, hS, hG, hN⟩ := P.exists_isGlued_spheres h0 h1 hcarried g
  exact craneYetterInvariant_eq_of_isGlued hC hD W e hrep G
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option, StateSum.card_simplex_zero])
    (by rw [Nat.card_eq_fintype_card, Fintype.card_sum]) hS hG
    ⟨L, SpatialFramedLink.isIsotopicUnoriented_refl L, A.tube, ψ, σ, hA, g⟩ hN

end Canon.CraneYetter

end
