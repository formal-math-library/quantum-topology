import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Threading beside a link

For an embedding and a link outside the closure of its range, threading a link of the source,
moved by the embedding and joined to the outside link, depends linearly on the threaded skein of
the source. In a thickened surface threading a stack gives the product of the threaded skeins.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {R : Type*} [CommRing R] {A : Rˣ}

/-- Beside a link of one colour outside the closure of the range of an embedding, threading a
coloured link moved by the embedding is a linear function of the threaded skein. -/
theorem SkeinModule.exists_linearMap_threadEach_union (Q : Polynomial R) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f)
    (C : FramedLink J N) (hC : Disjoint C.image (closure (range f))) :
    ∃ Ψ : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ (L : FramedLink I M) (hd : Disjoint (L.map hf hinj ho.injective_mfderiv).image C.image)
        (P : Fin L.numComponents → Polynomial R),
        threadEach o' A ((L.map hf hinj ho.injective_mfderiv).union C hd)
          (Fin.append P fun _ => Q) = Ψ (threadEach o A L P) := by
  let U : TopologicalSpace.Opens N := ⟨(closure (range f))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨C₀, hC₀⟩ := C.exists_map_subtypeVal_eq U fun p hp => hC.notMem_of_mem_left hp
  have hUo := o'.isOrientationPreserving_restrict U
  have hfg : Disjoint (range f) (range (Subtype.val : U → N)) := by
    rw [disjoint_left]
    rintro p hp ⟨u, rfl⟩
    exact u.2 (subset_closure hp)
  obtain rfl := (hC₀ Subtype.val_injective hUo.injective_mfderiv).symm
  exact ⟨(union₂ R A hf hinj ho contMDiff_subtype_val Subtype.val_injective hUo hfg).flip
    (threadEach (o'.restrict U) A C₀ fun _ => Q), fun L hd P =>
      threadEach_union_map L C₀ P _ hf hinj ho contMDiff_subtype_val Subtype.val_injective hUo
        hfg hd⟩

/-- Threading a link moved by an embedding, beside a link outside the closure of its range, is a
linear function of the threaded skein. -/
theorem SkeinModule.exists_linearMap_isThreading_union (P : Polynomial R)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (C : FramedLink J N)
    (hC : Disjoint C.image (closure (range f))) :
    ∃ Ψ : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ (L : FramedLink I M) (hd : Disjoint (L.map hf hinj ho.injective_mfderiv).image C.image)
        (x : SkeinModule o R A), IsThreading o A P L x →
        IsThreading o' A P ((L.map hf hinj ho.injective_mfderiv).union C hd) (Ψ x) := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_threadEach_union (A := A) P hf hinj ho C hC
  refine ⟨Ψ, fun L hd x hx => ?_⟩
  rw [isThreading_iff_eq_threadEach.1 hx, ← hΨ L hd fun _ => P]
  refine isThreading_iff_eq_threadEach.2 (congrArg (threadEach o' A _) (funext fun c => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · exact Fin.append_left (fun _ => P) (fun _ => P) i
  · exact Fin.append_right (fun _ => P) (fun _ => P) i

/-- A linear relation between three threaded links of the source holds for the threaded links
that they give beside a link outside the closure of the range of an embedding. -/
theorem SkeinModule.threaded_relation_of_embedding {P : Polynomial R} {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f)
    (C : FramedLink J N) (hC : Disjoint C.image (closure (range f))) {K K₁ K₂ : FramedLink I M}
    {L L₁ L₂ : FramedLink J N}
    (hd : Disjoint (K.map hf hinj ho.injective_mfderiv).image C.image)
    (hL : ((K.map hf hinj ho.injective_mfderiv).union C hd).IsIsotopic L)
    (hd₁ : Disjoint (K₁.map hf hinj ho.injective_mfderiv).image C.image)
    (hL₁ : ((K₁.map hf hinj ho.injective_mfderiv).union C hd₁).IsIsotopic L₁)
    (hd₂ : Disjoint (K₂.map hf hinj ho.injective_mfderiv).image C.image)
    (hL₂ : ((K₂.map hf hinj ho.injective_mfderiv).union C hd₂).IsIsotopic L₂)
    {x x₁ x₂ : SkeinModule o R A} (hx : IsThreading o A P K x) (hx₁ : IsThreading o A P K₁ x₁)
    (hx₂ : IsThreading o A P K₂ x₂) {p q : R} (hrel : x = p • x₁ + q • x₂)
    {y y₁ y₂ : SkeinModule o' R A} (hy : IsThreading o' A P L y) (hy₁ : IsThreading o' A P L₁ y₁)
    (hy₂ : IsThreading o' A P L₂ y₂) : y = p • y₁ + q • y₂ := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_isThreading_union (A := A) P hf hinj ho C hC
  rw [hy.unique ((isThreading_congr hL).1 (hΨ _ hd _ hx)),
    hy₁.unique ((isThreading_congr hL₁).1 (hΨ _ hd₁ _ hx₁)),
    hy₂.unique ((isThreading_congr hL₂).1 (hΨ _ hd₂ _ hx₂)), hrel, map_add, map_smul, map_smul]

namespace SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {oF : ManifoldOrientation I F} {P : Polynomial R}

omit [I.Boundaryless] in
/-- Threading a stack of two links gives the product of the threaded skeins. -/
theorem isThreading_stack {L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {x y : SkeinAlgebra oF R A}
    (hx : SkeinModule.IsThreading (Skein.thickeningOrientation oF) A P L x)
    (hy : SkeinModule.IsThreading (Skein.thickeningOrientation oF) A P K y) :
    SkeinModule.IsThreading (Skein.thickeningOrientation oF) A P (L.stack K)
      (show SkeinAlgebra oF R A from x * y) :=
  hx.union hy Skein.contMDiff_raise Skein.raise_injective (Skein.isOrientationPreserving_raise oF)
    Skein.contMDiff_lower Skein.lower_injective (Skein.isOrientationPreserving_lower oF)
    Skein.disjoint_range_raise_lower _


omit [I.Boundaryless] in
/-- The flat lift of a curve threads to the value of the polynomial at its class. -/
theorem isThreading_flatLift (γ : SimpleClosedCurve I F) :
    SkeinModule.IsThreading (Skein.thickeningOrientation oF) A P γ.flatLift
      (show SkeinAlgebra oF R A from Polynomial.aeval (mk oF R A γ.flatLift) P) := by
  refine (isThreading_flatBand_iff oF R A (fun _ : Fin 1 => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) P _).2 ?_
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]

end SkeinAlgebra

end Canon

end
