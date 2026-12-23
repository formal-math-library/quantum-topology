import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Published2.SkeinReversal

/-!
# Tests for the maps of skein modules that reverse orientation

* The formula `A w ↦ A'⁻¹ w`, the relation of the images of a skein triple, and the value for other
  maps.
* The map of a diffeomorphism has the map of the inverse as its inverse.
* The map of the identity of a manifold, and the mirror map of a thickened surface, are those of the
  library.
* On `ℝ³` the reflection exchanges `A` and `A⁻¹` in the Kauffman bracket of every framed link, so no
  linear map at one value of `A` could do the same.
-/

namespace Published2.SkeinReversal.Sanity

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] {A : Rˣ} {A' : R'ˣ} {σ : R →+* R'}

/-- The formula of the source: `A w` goes to `A'⁻¹` times the image of `w`. -/
theorem map_smul_unit (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) (j : M → M') (w : SkeinModule o R A) :
    map o o' σ hA j ((A : R) • w) = ((A'⁻¹ : R'ˣ) : R') • map o o' σ hA j w := by
  rw [map_smulₛₗ, ← SkeinModule.map_units_inv_of_map_eq σ hA, inv_inv]

/-- The relation of the images of a skein triple `(L₊, L₀, L∞)`: the two smoothings are
exchanged. -/
theorem map_skeinTriple (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Reverses o' j)
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModule.mk o' R' A' (Lp.map j) =
      (A' : R') • SkeinModule.mk o' R' A' (Li.map j) +
        ((A'⁻¹ : R'ˣ) : R') • SkeinModule.mk o' R' A' (L0.map j) := by
  have h' := congrArg (map o o' σ hA j) (SkeinModule.mk_skeinTriple o R A h)
  rwa [map_add, map_smul_unit, map_smulₛₗ, hA, map_mk hA hj hinj ho, map_mk hA hj hinj ho,
    map_mk hA hj hinj ho, add_comm] at h'

/-- For a map that is not an embedding reversing orientation the value is zero. -/
theorem map_eq_zero (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) {j : M → M'}
    (h : ¬ (ContMDiff I I' ∞ j ∧ Function.Injective j ∧ o.Reverses o' j)) :
    map o o' σ hA j = 0 := by
  refine LinearMap.ext fun w => ?_
  simp [map, SkeinModule.map_eq_zero_of_not h]

variable [T2Space M]

/-- The map of a diffeomorphism is bijective: its inverse is the map of the inverse diffeomorphism,
for the inverse isomorphism of the coefficients. -/
theorem map_map_symm {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) (hA' : σ' ((A'⁻¹ : R'ˣ) : R') = (A : R))
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (ho : o.Reverses o' Φ) (w : SkeinModule o' R' A') :
    map o o' σ hA Φ (map o' o σ' hA' Φ.symm w) = w := by
  have ho' : o'.Reverses o Φ.symm :=
    Manifold.Orientation.neg_preserves_iff.1 (Manifold.Orientation.Preserves.diffeomorph_symm ho)
  refine LinearMap.congr_fun (g := LinearMap.id) (f := (map o o' σ hA Φ).comp
    (map o' o σ' hA' Φ.symm)) (SkeinModule.hom_ext o' R' A' fun L => ?_) w
  rw [LinearMap.comp_apply, map_mk hA' Φ.symm.contMDiff Φ.symm.injective ho',
    map_mk hA Φ.contMDiff Φ.injective ho,
    FramedLink.map_map (FramedLink.coe_map Φ.symm.contMDiff Φ.symm.injective ho' L),
    show ⇑Φ ∘ ⇑Φ.symm = id from funext Φ.apply_symm_apply, FramedLink.map_id, LinearMap.id_apply]

/-- For the identity of `M`, with the opposite orientation on the source, and the identity of the
coefficients, the map is the equivalence that keeps the framed links and exchanges `A` and `A⁻¹`. -/
theorem map_id (w : SkeinModule (-o) R A) :
    map (-o) o (RingHom.id R) (A := A) (A' := A⁻¹) rfl id w = SkeinModule.negEquiv o R A w := by
  refine LinearMap.congr_fun (f := map (-o) o (RingHom.id R) (A := A) (A' := A⁻¹) rfl id)
    (g := (SkeinModule.negEquiv o R A).toLinearMap) (SkeinModule.hom_ext (-o) R A fun L => ?_) w
  refine (map_mk rfl contMDiff_id Function.injective_id
    (Manifold.Orientation.Preserves.id (-o)) L).trans ?_
  rw [FramedLink.map_id]
  rfl

/-- On a thickened surface the reflection in the height gives the mirror map of the skein
algebra. -/
theorem map_heightMirror [FiniteDimensional ℝ E] :
    map (thickenedOrientation o) (thickenedOrientation o) (RingHom.id R) (A := A) (A' := A⁻¹) rfl
      heightMirror = SkeinAlgebra.mirror o R A :=
  SkeinModule.hom_ext _ R A fun L => by
    rw [map_mk rfl contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o),
      SkeinAlgebra.mirror_mk]

/-- On `ℝ³`, whose skein module is free on the empty link, the reflection keeps the coordinate of
every element, the Kauffman bracket, and exchanges `A` and `A⁻¹`. -/
theorem bracket_map_crossingMirror (w : SkeinModule (Manifold.Orientation.euclidean 3) R A) :
    SkeinModule.bracket A⁻¹ (map (Manifold.Orientation.euclidean 3)
      (Manifold.Orientation.euclidean 3) (RingHom.id R) rfl crossingMirror w) =
        SkeinModule.bracket A w := by
  obtain ⟨r, rfl⟩ : ∃ r : R, w = r • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
    ⟨_, ((SkeinModule.bracketEquiv A).symm_apply_apply w).symm⟩
  rw [map_smulₛₗ, map_mk rfl (crossingMirror.contDiff (n := ∞)).contMDiff crossingMirror.injective
    reverses_crossingMirror, FramedLink.map_empty, map_smul, map_smul, SkeinModule.bracket_mk,
    SkeinModule.bracket_mk, FramedLink.bracket_empty, FramedLink.bracket_empty]
  rfl

/-- So the Kauffman bracket of the mirror image of a framed link of `ℝ³` at `A⁻¹` is the bracket of
the link at `A`. -/
theorem bracket_image_crossingMirror (A : Rˣ)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ((L.map crossingMirror).bracket A⁻¹ : R) = L.bracket A := by
  have h := bracket_map_crossingMirror (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L)
  rwa [map_mk rfl (crossingMirror.contDiff (n := ∞)).contMDiff crossingMirror.injective
    reverses_crossingMirror, SkeinModule.bracket_mk, SkeinModule.bracket_mk] at h

/-- A map that reverses orientation need not give a linear map at one value of `A`: for `A = 2` no
linear endomorphism of the skein module of `ℝ³` sends the class of every framed link to the class of
its image under the reflection. -/
theorem not_exists_linearMap :
    ¬ ∃ f : SkeinModule (Manifold.Orientation.euclidean 3) ℂ (Units.mk0 2 two_ne_zero) →ₗ[ℂ]
        SkeinModule (Manifold.Orientation.euclidean 3) ℂ (Units.mk0 2 two_ne_zero),
      ∀ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        f (SkeinModule.mk _ ℂ _ L) = SkeinModule.mk _ ℂ _ (L.map crossingMirror) := by
  rintro ⟨f, hf⟩
  have hkink (A : ℂˣ) := congrArg (SkeinModule.bracket A) (Kink.mk_kink ℂ A)
  simp only [SkeinModule.bracket_mk, map_smul, FramedLink.bracket_empty, smul_eq_mul, mul_one]
    at hkink
  have h := congrArg f (SkeinModule.mk_eq_bracket_smul _ Kink.kink)
  rw [map_smul, hf, hf, FramedLink.map_empty] at h
  have h' := congrArg (SkeinModule.bracket _) h
  have h₁ := bracket_image_crossingMirror (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ Kink.kink
  rw [map_smul, SkeinModule.bracket_mk, SkeinModule.bracket_mk, FramedLink.bracket_empty,
    smul_eq_mul, mul_one] at h'
  rw [inv_inv, h', hkink, hkink] at h₁
  norm_num at h₁

end Published2.SkeinReversal.Sanity
