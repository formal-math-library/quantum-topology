import Canon.Skein.Algebra.Kauffman
import Canon.Models.LinkStacking

noncomputable section

open Set LaurentPolynomial
open scoped Manifold ContDiff

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- Isotopic framed links have the same class in `K_A(F)`.
See more: przytycki-sikora, p.12, prose, unnumbered.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.of_eq_of_isotopic {L L' : FramedLink (F × Ioo (-1 : ℝ) 1)}
    (h : L.Isotopic L') : SkeinAlgebra.of F o R A L = SkeinAlgebra.of F o R A L' := by
  unfold SkeinAlgebra.of
  rw [Quot.sound h]

/-- The skein module sends the class of a framed link to its class in `K_A(F)`.
See more: przytycki-sikora, p.12, prose, unnumbered.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.ofSkeinModule_mk_single (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    SkeinAlgebra.ofSkeinModule F o R A
      (Submodule.Quotient.mk (.single (Quot.mk _ L) 1)) = SkeinAlgebra.of F o R A L := by
  rw [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  rfl

/-- Every product `[L₁][L₂]` in `K_A(F)` is the class of a single framed link: the union of `L₁`
pushed into `F × (0,1)` and `L₂` pushed into `F × (-1,0)`.
See more: przytycki-sikora, p.12, prose, unnumbered.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.exists_of_mul_of (L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ L : FramedLink (F × Ioo (-1 : ℝ) 1),
      SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L := by
  obtain ⟨L₁', h₁, hu⟩ := LinkStacking.exists_isotopic_above F L₁
  obtain ⟨L₂', h₂, hd⟩ := LinkStacking.exists_isotopic_below F L₂
  have hdisj : ∀ k₁ k₂ x y, L₁'.toFun k₁ x ≠ L₂'.toFun k₂ y := fun k₁ k₂ x y h => by
    have h' := hu k₁ x
    rw [h] at h'
    linarith [hd k₂ y]
  refine ⟨LinkStacking.union L₁' L₂' hdisj, ?_⟩
  rw [SkeinAlgebra.of_eq_of_isotopic F o R A h₁, SkeinAlgebra.of_eq_of_isotopic F o R A h₂]
  refine (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (s := stackRel F o R A)
    (Or.inl ⟨L₁', L₂', _, ?_, ?_, LinkStacking.ribbon_union L₁' L₂' hdisj, rfl, rfl⟩))
  · rintro p ⟨k, θ, s, rfl⟩
    exact hu k _
  · rintro p ⟨k, θ, s, rfl⟩
    exact hd k _

/-- `ofSkeinModule : K_A(F × (-1,1)) → K_A(F)` is onto: the classes of framed links span `K_A(F)`.
See more: przytycki-sikora, p.12, prose, unnumbered.
See more: korinman-stated-skein-survey, §1, prose.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.ofSkeinModule_surjective :
    Function.Surjective (SkeinAlgebra.ofSkeinModule F o R A) := by
  let P : Submodule R (SkeinAlgebra F o R A) :=
    Submodule.span R (Set.range (SkeinAlgebra.of F o R A))
  have hPle : P ≤ LinearMap.range (SkeinAlgebra.ofSkeinModule F o R A) :=
    Submodule.span_le.2 (by
      rintro _ ⟨L, rfl⟩
      exact ⟨_, SkeinAlgebra.ofSkeinModule_mk_single F o R A L⟩)
  have hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨L₁, rfl⟩ := ha
        obtain ⟨L₂, rfl⟩ := hb
        obtain ⟨L, hL⟩ := SkeinAlgebra.exists_of_mul_of F o R A L₁ L₂
        rw [hL]
        exact Submodule.subset_span ⟨L, rfl⟩
      | zero => rw [mul_zero]; exact P.zero_mem
      | add b c _ _ hb hc => rw [mul_add]; exact P.add_mem hb hc
      | smul r b _ hb => rw [mul_smul_comm]; exact P.smul_mem r hb
    | zero => rw [zero_mul]; exact P.zero_mem
    | add a c _ _ ha hc => rw [add_mul]; exact P.add_mem ha hc
    | smul r a _ ha => rw [smul_mul_assoc]; exact P.smul_mem r ha
  have hone : (1 : SkeinAlgebra F o R A) ∈ P := by
    have h1 : SkeinAlgebra.of F o R A (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) = 1 :=
      (RingQuot.mkAlgHom_rel R (s := stackRel F o R A) (Or.inr (Or.inl ⟨_,
        eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k, rfl, rfl⟩))).trans (map_one _)
    rw [← h1]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hall : ∀ x : SkeinAlgebra F o R A, x ∈ P := by
    intro x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (stackRel F o R A) x
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact P.smul_mem r hone
    | grade1 c =>
      obtain ⟨L, rfl⟩ := Quot.exists_rep c
      exact Submodule.subset_span ⟨L, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
    | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
  intro x
  exact LinearMap.mem_range.1 (hPle (hall x))

/-- See more: przytycki-sikora, p.12, prose, unnumbered.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.ofSkeinModule_bijective_iff :
    Function.Bijective (SkeinAlgebra.ofSkeinModule F o R A) ↔
      Function.Injective (SkeinAlgebra.ofSkeinModule F o R A) :=
  ⟨fun h => h.1, fun h => ⟨h, SkeinAlgebra.ofSkeinModule_surjective F o R A⟩⟩

/-- The injective half, from the product of the print: if the skein module `K_A(F × (-1,1))`
carries a bilinear product `m`, associative, with the empty link as two-sided unit, under which
`[L₁] · [L₂] = [L]` whenever `L₁` lies in `F × (0,1)`, `L₂` in `F × (-1,0)` and `L` is their union
then
`ofSkeinModule` is injective (its left inverse is `x ↦ x · [∅]`, through `K_A(F)` acting on the
module by left product). That such an `m` exists is the well-definedness of the print's product,
not proved here.
See more: przytycki-sikora, p.12, prose, unnumbered.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.ofSkeinModule_injective_of_mul
    (m : skeinModule (F × Ioo (-1 : ℝ) 1) o R A →ₗ[R]
      skeinModule (F × Ioo (-1 : ℝ) 1) o R A →ₗ[R] skeinModule (F × Ioo (-1 : ℝ) 1) o R A)
    (hstack : ∀ L₁ L₂ L : FramedLink (F × Ioo (-1 : ℝ) 1), (∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) →
      (∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0) → L.ribbon = L₁.ribbon ∪ L₂.ribbon →
      m (Submodule.Quotient.mk (.single (Quot.mk _ L₁) 1))
        (Submodule.Quotient.mk (.single (Quot.mk _ L₂) 1)) =
        Submodule.Quotient.mk (.single (Quot.mk _ L) 1))
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hone_left : ∀ x,
      m (Submodule.Quotient.mk (.single (Quot.mk _ (FramedLink.empty _)) 1)) x = x)
    (hone_right : ∀ x,
      m x (Submodule.Quotient.mk (.single (Quot.mk _ (FramedLink.empty _)) 1)) = x) :
    Function.Injective (SkeinAlgebra.ofSkeinModule F o R A) := by
  set e : skeinModule (F × Ioo (-1 : ℝ) 1) o R A :=
    Submodule.Quotient.mk (.single (Quot.mk _ (FramedLink.empty _)) 1)
  let Φ : FreeAlgebra R (FramedLinkClass (F × Ioo (-1 : ℝ) 1)) →ₐ[R]
      Module.End R (skeinModule (F × Ioo (-1 : ℝ) 1) o R A) :=
    FreeAlgebra.lift R fun c => m (Submodule.Quotient.mk (.single c 1))
  have hΦι : ∀ c, Φ (FreeAlgebra.ι R c) = m (Submodule.Quotient.mk (.single c 1)) :=
    fun c => FreeAlgebra.lift_ι_apply _ _
  have hΦlin : ∀ z, Φ (Finsupp.linearCombination R (FreeAlgebra.ι R) z) =
      m (Submodule.Quotient.mk z) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, Submodule.Quotient.mk_add, map_add]
    | single c r =>
      rw [Finsupp.linearCombination_single, map_smul, hΦι, (Finsupp.smul_single_one c r).symm,
        Submodule.Quotient.mk_smul, map_smul]
  have hrel : ∀ ⦃x y⦄, stackRel F o R A x y → Φ x = Φ y := by
    rintro x y (⟨L₁, L₂, L, h₁, h₂, h, rfl, rfl⟩ | ⟨L, hL, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
    · rw [map_mul, hΦι, hΦι, hΦι]
      refine LinearMap.ext fun x => ?_
      rw [Module.End.mul_apply, ← hassoc, hstack L₁ L₂ L h₁ h₂ h]
    · have hiso : (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) =
          Quot.mk _ (FramedLink.empty _) := by
        refine Quot.sound ⟨ContinuousMap.id _,
          ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, ?_⟩
        rw [hL, image_empty]
        refine Eq.symm ?_
        exact eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k
      rw [hΦι, hiso, map_one]
      exact LinearMap.ext hone_left
    · rw [hΦlin, map_zero, (Submodule.Quotient.mk_eq_zero _).2 hz, map_zero]
  let Ψ := RingQuot.liftAlgHom R (s := stackRel F o R A) ⟨Φ, hrel⟩
  have hleft : ∀ v, Ψ (SkeinAlgebra.ofSkeinModule F o R A v) e = v := by
    intro v
    induction v using Submodule.Quotient.induction_on with
    | H z =>
      rw [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, RingQuot.liftAlgHom_mkAlgHom_apply, hΦlin]
      exact hone_right _
  exact Function.LeftInverse.injective (g := fun a => Ψ a e) hleft

/-- `ofSkeinModule` is bijective, given the product of the print on the skein module
(`ofSkeinModule_injective_of_mul`): That this bijection carries `m` to the product is not proved
here.
See more: przytycki-sikora, p.12, prose, unnumbered.
See more: korinman-stated-skein-survey, §1, prose.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem SkeinAlgebra.ofSkeinModule_bijective_of_mul
    (m : skeinModule (F × Ioo (-1 : ℝ) 1) o R A →ₗ[R]
      skeinModule (F × Ioo (-1 : ℝ) 1) o R A →ₗ[R] skeinModule (F × Ioo (-1 : ℝ) 1) o R A)
    (hstack : ∀ L₁ L₂ L : FramedLink (F × Ioo (-1 : ℝ) 1), (∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) →
      (∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0) → L.ribbon = L₁.ribbon ∪ L₂.ribbon →
      m (Submodule.Quotient.mk (.single (Quot.mk _ L₁) 1))
        (Submodule.Quotient.mk (.single (Quot.mk _ L₂) 1)) =
        Submodule.Quotient.mk (.single (Quot.mk _ L) 1))
    (hassoc : ∀ x y z, m (m x y) z = m x (m y z))
    (hone_left : ∀ x,
      m (Submodule.Quotient.mk (.single (Quot.mk _ (FramedLink.empty _)) 1)) x = x)
    (hone_right : ∀ x,
      m x (Submodule.Quotient.mk (.single (Quot.mk _ (FramedLink.empty _)) 1)) = x) :
    Function.Bijective (SkeinAlgebra.ofSkeinModule F o R A) :=
  (SkeinAlgebra.ofSkeinModule_bijective_iff F o R A).2
    (SkeinAlgebra.ofSkeinModule_injective_of_mul F o R A m hstack hassoc hone_left hone_right)

end Kauffman
