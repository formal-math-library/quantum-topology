/-
The Seifert matrix presentation of the Blanchfield pairing of a knot: proof.
-/
import Canon.Lemmas.Knot.Blanchfield.BlanchfieldValue
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.StandardForms.Blanchfield.ChartPresentation
import Canon.Lemmas.StandardForms.Blanchfield.PushOff
import Canon.StandardForms.Blanchfield.Statements

/-!
# The Seifert matrix presentation of the Blanchfield pairing

The surface is moved off the pole by a rotation; in that chart the curves dual to a basis of the
surface lift to a sheet and the intersection numbers of their lifts are linking numbers.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Metric Set Knot Topology
open scoped Manifold ContDiff

namespace StandardForms.Blanchfield

/-- The Seifert matrix presents the Blanchfield pairing.

Route: the covering and the sesquilinear pairing are those of `Knot.exists_isLinkingNumberCovering`
and `Knot.exists_sesquilinear_blanchfieldValue`.  A rotation takes the pole off the surface
(`StandardForms.Blanchfield.exists_orientedSurface_preimage`), so that the work is done in `ℝ³`; a
positive push-off is homotopic to the small push-offs of that chart
(`StandardForms.Blanchfield.eventually_pushOff_homotopic`).  Alexander duality is
`StandardForms.Blanchfield.exists_linkingEquiv_cutOpen`, linking numbers of classes being
intersection numbers in the sphere (`StandardForms.Blanchfield.IsLinkingNumber.unique`).
Departures: instead of a Mayer–Vietoris sequence of the covering cut along the surface, the
module is presented by `Knot.IsSeifertMatrix.isPresentationMatrix_of_eq_inv_componentLinkingHom`;
instead of Poincaré duality, the values are intersection numbers of chains of the lifted collar
(`Knot.exists_values_of_lifted_chains`); that the lifts have exactly these relations follows from
the values (`Alexander.exists_seifertModule_equiv_of_pairing_values`). -/
theorem seifertMatrix_presents_blanchfieldPairing_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      Knot.IsLinkingNumberCovering K p t) ∧
    (∀ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsSeifertSurface K F →
      ∃ f : C(F, ↥Fᶜ), IsPositivePushOff K F f) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E)
      (h : Knot.IsLinkingNumberCovering K p t),
    ∃ Bl : t.DeckHomology h.1 →ₗ[ℤ[T;T⁻¹]] t.DeckHomology h.1
        →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom] FractionRing ℤ[T;T⁻¹] ⧸
          LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      (∀ a b q, Knot.IsBlanchfieldValue h a b q ↔ Bl a b = q) ∧
      ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ)) (g : ℕ),
        IsPositivePushOff K F f → Surface.IsOfType F g 1 0 →
      ∀ d : _root_.Module.Basis (Fin (2 * g)) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of F)),
      (∃! A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsSeifertMatrixInBasis K F f d A) ∧
      (∃! e : _root_.Module.Basis (Fin (2 * g)) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥Fᶜ)),
        ∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) ∧
      (∀ x : E, (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ →
        ∃ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
          Set.range s = connectedComponentIn
            {z | (p z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ} x) ∧
      ∀ A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsSeifertMatrixInBasis K F f d A →
      IsUnit ((A.map C - (T 1 : ℤ[T;T⁻¹]) • A.transpose.map C).map
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) ∧
      ∀ e : _root_.Module.Basis (Fin (2 * g)) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥Fᶜ)),
        (∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) →
      ∀ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) →
      ∀ u : Fin (2 * g) → t.DeckHomology h.1,
        (∀ i, u i = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s)).hom (e i)) →
        Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] u) ∧
          LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] u) = LinearMap.range
            (Matrix.mulVecLin ((T 1 : ℤ[T;T⁻¹]) • A.map C - A.transpose.map C)) ∧
          ∀ v w, Bl (Fintype.linearCombination ℤ[T;T⁻¹] u v)
            (Fintype.linearCombination ℤ[T;T⁻¹] u w) = A.blanchfieldValue v w := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨exists_isLinkingNumberCovering K, fun F hF => exists_isPositivePushOff hF,
    fun {E} _ p t h => ?_⟩
  obtain ⟨Bl, hBl⟩ := exists_sesquilinear_blanchfieldValue h h.isTorsion_deckHomology
  have hBl' : ∀ a b q, IsBlanchfieldValue h a b q ↔ Bl.flip a b = q :=
    fun a b q => (hBl b a q).trans eq_comm
  refine ⟨Bl.flip, hBl', fun F f g hf hg d => ?_⟩
  have hF : IsSeifertSurface K F := hf.1
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem F).1 hF.ne_univ
  obtain ⟨R, hdetR, hRq⟩ := exists_rotation_pole q
  have hR : ∀ y ∈ F,
      (y : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single (3 : Fin 4) 1) :=
    fun y hy hyq => hq (Subtype.ext (hyq.trans hRq) ▸ hy)
  obtain ⟨k, ν, hk, hF', -⟩ := exists_orientedSurface_preimage hF hg R hR
  let Φ := Manifold.sphereDiffeomorph (n := 3) R
  let F' : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => Φ (stereoInv y)) ⁻¹' F
  have hemb : IsEmbedding fun x : F' => (⟨_, x.2⟩ : F) :=
    ((Φ.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv).comp
      IsEmbedding.subtypeVal).codRestrict F _
  have hsurj : Function.Surjective fun x : F' => (⟨_, x.2⟩ : F) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ : Φ.symm y ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      intro hpole
      refine hR y hy ?_
      rw [← Φ.apply_symm_apply y, mem_singleton_iff.1 hpole, Manifold.coe_sphereDiffeomorph]
      rfl
    refine ⟨⟨x, ?_⟩, Subtype.ext ?_⟩
    · show Φ (stereoInv x) ∈ F
      rw [hx, Φ.apply_symm_apply]
      exact hy
    · show Φ (stereoInv x) = y
      rw [hx, Φ.apply_symm_apply]
  let χ : F' ≃ₜ F := hemb.toHomeomorphOfSurjective hsurj
  have hχ : ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) := fun x => rfl
  obtain ⟨⟨A, hA, huniq⟩, hdual, hsec, hpres⟩ :=
    presentation_of_chart h Bl.flip hBl' R hdetR (fun s => congrArg Subtype.val (hk s)) hF'
      (fun y hy => (hF.2.2 y hy).mem hy) χ hχ f
      ((eventually_pushOff_homotopic R hdetR hR hk (fun _ => Iff.rfl) hF' hf (χ : C(F', F))
        fun x => Subtype.ext (hχ x)).mono fun ε ⟨φ, hφ, hφf⟩ =>
          ⟨φ, fun x => congrArg Subtype.val (hφ x), hφf⟩) d
  exact ⟨⟨A, ⟨hf, hA⟩, fun B hB => huniq B hB.2⟩, hdual, hsec, fun B hB => hpres B hB.2⟩

end StandardForms.Blanchfield
