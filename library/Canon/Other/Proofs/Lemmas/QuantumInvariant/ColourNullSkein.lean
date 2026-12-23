import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.NullSkein
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# The colour `r - 1` is null

At a `4r`-th root of unity a skein of a thickened surface that threads `S_{r-1}` along a component
of a link pairs to zero with every link of space under every embedding, so it is a null skein. In
particular every simple closed curve satisfies `S_{r-1} = 0` in the operator algebra.

## Main results

* `Canon.SkeinModule.unionMap_threadEach_eq_zero`: the colour `r - 1` pairs to zero in space;
* `Canon.QuantumRep.threadEach_mem_nullSkeinIdeal`: such a skein is null;
* `Canon.QuantumRep.aeval_flatLift_mem_nullSkeinIdeal`: the case of a curve;
* `Canon.QuantumRep.isIntegral_flatLift`: curve operators are integral.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- At a `4r`-th root of unity at which `A² - A⁻²` and `r` are regular, a skein with the colour
`r - 1` on a component pairs to zero with every link of space, under every embedding. -/
theorem SkeinModule.unionMap_threadEach_eq_zero
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    {f : M → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o (standardOrientation 3) f)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range f))
    (L : FramedLink I M) (P : Fin L.numComponents → R[X]) (i : Fin L.numComponents)
    (hP : P i = Chebyshev.S R ((r : ℤ) - 1)) :
    SkeinModule.unionMap R A hf hinj ho K hK (SkeinModule.threadEach o A L P) = 0 := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (SkeinModule (standardOrientation 3) R A)
    exact Subsingleton.elim _ _
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  -- a relatively compact neighbourhood of the link
  obtain ⟨W, hWo, hLW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure L.isCompact_image
  let U : TopologicalSpace.Opens M := ⟨W, hWo⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨(f '' closure W)ᶜ, (hWc.image hf.continuous).isClosed.isOpen_compl⟩
  obtain ⟨L', rfl⟩ := FramedLink.exists_map_eq (f := (Subtype.val : U → M)) contMDiff_subtype_val
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val U) L
    (hLW.trans_eq Subtype.range_coe.symm)
  obtain ⟨K', rfl⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → _)) contMDiff_subtype_val
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val V) K
    (subset_compl_iff_disjoint_right.2 (hK.mono_right (image_subset_range _ _)) |>.trans_eq
      Subtype.range_coe.symm)
  set g : U → EuclideanSpace ℝ (Fin 3) := f ∘ Subtype.val
  have hg : ContMDiff I (𝓡 3) ∞ g := hf.comp contMDiff_subtype_val
  have hgi : Injective g := hinj.comp Subtype.val_injective
  have hgo : IsOrientationPreserving (o.restrict U) (standardOrientation 3) g :=
    ho.comp (o.isOrientationPreserving_restrict U) (hf.mdifferentiable (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
  have hgV : Disjoint (range g) (range (Subtype.val : V → EuclideanSpace ℝ (Fin 3))) := by
    rw [Subtype.range_coe]
    exact disjoint_compl_right.mono_left
      (range_subset_iff.2 fun x => mem_image_of_mem f (subset_closure x.2))
  set z := SkeinModule.threadEach (o.restrict U) A L' P with hz
  have hmap : SkeinModule.threadEach o A
      (L'.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U).injective_mfderiv) P =
      SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U) z :=
    SkeinModule.threadEach_map L' P _ _ _
  have hunion : SkeinModule.unionMap R A hf hinj ho _ hK
      (SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U) z) =
      SkeinModule.union₂ R A hg hgi hgo contMDiff_subtype_val Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict V) hgV z
        (SkeinModule.mk _ R A K') := by
    refine LinearMap.congr_fun (f := (SkeinModule.unionMap R A hf hinj ho _ hK).comp
      (SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)))
      (g := (SkeinModule.union₂ R A hg hgi hgo contMDiff_subtype_val Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict V) hgV).flip
        (SkeinModule.mk _ R A K')) (SkeinModule.hom_ext fun N => ?_) z
    rw [LinearMap.comp_apply, SkeinModule.map_mk, SkeinModule.unionMap_mk, LinearMap.flip_apply,
      SkeinModule.union₂_mk]
    exact congrArg _ (FramedLink.union_congr N.map_map rfl _ _)
  rw [hmap, hunion, ← SkeinModule.threadEach_X K', hz,
    ← SkeinModule.threadEach_union_map L' K' P (fun _ => X) hg hgi hgo contMDiff_subtype_val
      Subtype.val_injective ((standardOrientation 3).isOrientationPreserving_restrict V) hgV
      (L'.disjoint_image_map hg hgi hgo.injective_mfderiv (hgV.symm.mono_left
        (by rw [FramedLink.image_map]; exact image_subset_range _ _)))]
  refine Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero ?_
  exact (Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero hreg hr hA hrr _
    (Fin.castAdd _ i) _ ((Fin.append_left (u := P) (v := fun _ => X) i).trans hP))

namespace QuantumRep

variable [Fact (Module.finrank ℝ E = 2)]

/-- At a `4r`-th root of unity a link of a thickened surface with the colour `r - 1` on a
component is a null skein. -/
theorem threadEach_mem_nullSkeinIdeal
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    (L : FramedLink (I.prod 𝓘(ℝ)) (M × openUnitInterval)) (P : Fin L.numComponents → R[X])
    (i : Fin L.numComponents) (hP : P i = Chebyshev.S R ((r : ℤ) - 1)) :
    (SkeinModule.threadEach (Skein.thickeningOrientation o) A L P : SkeinAlgebra o R A) ∈
      nullSkeinIdeal o R A :=
  mem_nullSkeinIdeal_of_forall_pairing fun _ hf hinj ho => mem_pairingRadical.2 fun K hK =>
    SkeinModule.unionMap_threadEach_eq_zero hreg hr hA hrr hf hinj ho K hK L P i hP

/-- At a `4r`-th root of unity `S_{r-1}` of a simple closed curve is a null skein. -/
theorem aeval_flatLift_mem_nullSkeinIdeal
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    (γ : SimpleClosedCurve I M) :
    aeval (SkeinAlgebra.mk o R A γ.flatLift) (Chebyshev.S R ((r : ℤ) - 1)) ∈
      nullSkeinIdeal o R A := by
  have h := (isThreading_flatBand_iff o R A (fun _ : Fin 1 => γ)
    (fun a b hab => absurd (Subsingleton.elim a b) hab) (Chebyshev.S R ((r : ℤ) - 1))
    (aeval (SkeinAlgebra.mk o R A γ.flatLift) (Chebyshev.S R ((r : ℤ) - 1)))).2 (by simp)
  exact (SkeinModule.isThreading_iff_eq_threadEach.1 h).symm ▸
    threadEach_mem_nullSkeinIdeal hreg hr hA hrr γ.flatLift _ (0 : Fin 1) rfl

/-- At a `4r`-th root of unity the operator of a simple closed curve is integral over the
scalars, a root of `S_{r-1}`. -/
theorem isIntegral_flatLift
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    (γ : SimpleClosedCurve I M) :
    IsIntegral R (Ideal.Quotient.mk (nullSkeinIdeal o R A) (SkeinAlgebra.mk o R A γ.flatLift)) := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (OperatorAlgebra o R A)
    exact ⟨1, monic_one, Subsingleton.elim _ _⟩
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine ⟨Chebyshev.S R (n : ℤ), (chebyshevS_monic_and_natDegree R n).1, ?_⟩
  rw [← aeval_def, ← Ideal.Quotient.mkₐ_eq_mk R, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  simpa using aeval_flatLift_mem_nullSkeinIdeal hreg hr hA hrr γ

end QuantumRep

end Canon

end
