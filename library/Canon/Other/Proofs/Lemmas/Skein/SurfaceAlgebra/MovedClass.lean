import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Classes moved by an embedding of a surface in itself

If an embedding of a surface in itself moves some element of a skein algebra whose parameter is a
specialisation of the generic one, it moves the class of a link, and the difference of the two
classes is a non-zero element of the generic algebra with the expected specialisations.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {f : F → F} (hf : ContMDiff I I ∞ f) (hinj : Function.Injective f)
  (ho : IsOrientationPreserving o o f)

/-- Specialising commutes with the maps induced by embeddings. -/
theorem specialize_map {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ)
    (x : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter) :
    specialize g a (inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho x) =
      inducedMap S a hf hinj ho (specialize g a x) := by
  induction x using induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L => simp only [map_smul, map_smulₛₗ, specialize_mk, inducedMap_mk]

/-- An embedding that moves an element moves the class of a link. -/
theorem exists_map_mk_ne {R : Type*} [CommRing R] {A : Rˣ}
    (hx : ∃ x, inducedMap R A hf hinj ho x ≠ x) :
    ∃ L, inducedMap R A hf hinj ho (mk o R A L) ≠ mk o R A L := by
  obtain ⟨x, hx⟩ := hx
  by_contra! h
  refine hx ?_
  clear hx
  induction x using induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add, hu, hv]
  | hmk r L => rw [map_smul, h L]

/-- An embedding that moves an element at some parameter gives a non-zero generic element, the
difference of the classes of a link and its image, which vanishes at every parameter where the
embedding acts as the identity. -/
theorem exists_generic_ne_zero_of_moved {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ)
    (hx : ∃ x, inducedMap S a hf hinj ho x ≠ x) :
    ∃ L, inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho (mk o _ genericParameter L) -
      mk o ℂ[T;T⁻¹] genericParameter L ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_map_mk_ne hf hinj ho hx
  refine ⟨L, fun h => hL ?_⟩
  have := congrArg (specialize g a) h
  rwa [map_sub, specialize_map, specialize_mk, map_zero, sub_eq_zero] at this

end Canon.SkeinAlgebra

end
