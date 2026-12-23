/-
Tests for the homomorphisms of skein algebras induced by embeddings and by mapping classes.
-/
import Canon.Published2.SkeinAlgebraMap
import Canon.Skein.CurveClass
import Canon.Skein.TwicePuncturedDisc.Generators
import Canon.Skein.TwicePuncturedDisc.Rotation
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants

/-!
# Tests for the functoriality of skein algebras

* Values: `f_*` sends the class of a framed link to the class of its image, and the class of a
  simple closed curve `C` of the surface, framed vertically, to the class of `f(C)`; it is the only
  linear map with the first property, and as a linear map it is the map of skein modules of the
  thickened embedding.
* Functoriality: identity, composites, isotopic embeddings.
* An example: the inclusion of the twice-punctured disc in the plane sends the two loops around the
  holes and the loop around both to the value `-(A² + A⁻²)` of a circle that bounds a disc. So
  `f_*` need not be injective.
* The isomorphism of a diffeomorphism: its inverse, and the rotation of the twice-punctured disc.
* Mapping classes: the class of `f` acts by `f_*`; the half-turn of the twice-punctured disc
  exchanges the loops around the two holes, so the action is not trivial, and diffeomorphisms
  isotopic to the identity act trivially.
* On the torus the class of a matrix `M` of `SL(2, ℤ)` moves the slopes of curves by `M`, and only
  the matrices `1` and `-1` act trivially. The reflection `(z, w) ↦ (z⁻¹, w)` of the torus reverses
  the orientation, and for `A ^ 2 ≠ 1` no automorphism acts on the curves as it does.
-/

namespace Published2.SkeinAlgebra.Sanity

open scoped Manifold ContDiff
open Function Set TopologicalSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {F'' : Type*} [TopologicalSpace F''] [ChartedSpace H'' F''] [IsManifold I'' ∞ F''] [T2Space F'']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {o'' : Manifold.Orientation I'' F''} {R : Type*} [CommRing R] {A : Rˣ}

/-! ### Values on links and curves -/

/-- The homomorphism of an embedding `f` sends the class of a framed link `L` to the class of every
framed link whose underlying set is the image of `L` under `(x, t) ↦ (f x, t)`. -/
theorem map_mk {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ))
    (hL : (L' : Set (F' × ℝ)) = (fun p : F × ℝ => (f p.1, p.2)) '' (L : Set (F × ℝ))) :
    map hf hinj ho R A (Skein.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A L' :=
  Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq hf hinj ho hL

/-- The image of a framed link under a thickened embedding is a framed link, so that the value on
its class is never a default value. -/
theorem exists_coe_eq_image {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ),
      (L' : Set (F' × ℝ)) = (fun p : F × ℝ => (f p.1, p.2)) '' (L : Set (F × ℝ)) :=
  ⟨_, Skein.FramedLink.coe_map_prodMap_id hf hinj ho L⟩

/-- The homomorphism of an embedding is the only linear map that sends the class of every framed
link to the class of its image. -/
theorem eq_map {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    (φ : Skein.SkeinAlgebra o R A →ₗ[R] Skein.SkeinAlgebra o' R A)
    (hφ : ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (L' : Skein.FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ)),
      (L' : Set (F' × ℝ)) = (fun p : F × ℝ => (f p.1, p.2)) '' (L : Set (F × ℝ)) →
        φ (Skein.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A L') :
    φ = (map hf hinj ho R A).toLinearMap := by
  refine Skein.SkeinModule.hom_ext _ _ _ fun L => ?_
  obtain ⟨L', hL'⟩ := exists_coe_eq_image hf hinj ho L
  exact (hφ L L' hL').trans (map_mk hf hinj ho L L' hL').symm

/-- As a linear map, the homomorphism of an embedding `f` of surfaces is the homomorphism of skein
modules of the embedding `(x, t) ↦ (f x, t)` of the thickened surfaces. -/
theorem toLinearMap_map {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) :
    (map hf hinj ho R A).toLinearMap = Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o') R A (fun p : F × ℝ => (f p.1, p.2)) :=
  rfl

/-- On curves of the surface: the class of a system of disjoint simple closed curves `C`, with its
vertical framing, is sent to the class of `f(C)`. -/
theorem map_curveClass {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {C : Set F} (hint : ∀ x ∈ C, I.IsInteriorPoint x)
    (hC : ∃ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    map hf hinj ho R A (Skein.curveClass o R A C) = Skein.curveClass o' R A (f '' C) := by
  have hint' : ∀ y ∈ f '' C, I'.IsInteriorPoint y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB, -⟩ := ho x
    exact (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨B.symm v, by rw [← hB, LinearEquiv.apply_symm_apply]⟩) (hint x hx)
  rw [Skein.curveClass_of_forall_isInteriorPoint o R A hint,
    Skein.curveClass_of_forall_isInteriorPoint o' R A hint']
  exact Skein.SkeinAlgebra.map_mk_ofSet_prod o o' R A hf hinj ho hC

/-- A value: when the image of a curve `C` is the circle of a coordinate square `ψ` of the target,
so that it bounds a disc there, the class of `C` is sent to `-(A² + A⁻²)`. -/
theorem map_curveClass_of_disc {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {C : Set F} (hint : ∀ x ∈ C, I.IsInteriorPoint x)
    (hC : ∃ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1)
    {ψ : EuclideanSpace ℝ (Fin 2) → F'} (hψ : ContMDiff (𝓡 2) I' ∞ ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡 2) I' ψ x)) (hψi : InjOn ψ {x | ∀ k, |x k| ≤ 3})
    (hψC : ψ '' Metric.sphere 0 (3 / 2) = f '' C) :
    map hf hinj ho R A (Skein.curveClass o R A C) =
      algebraMap R _ (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) := by
  rw [map_curveClass hf hinj ho hint hC, ← hψC, Skein.curveClass_of_exists_bands o' R A
    (Skein.SkeinModule.exists_isBandFamily_circle_chart hψ hbij hψi),
    Skein.SkeinModule.mk_ofSet_circle_chart _ R A hψ hbij hψi, Algebra.algebraMap_eq_smul_one,
    neg_smul, sq, sq]
  rfl

/-! ### Functoriality -/

/-- The identity induces the identity. -/
theorem map_id (x : Skein.SkeinAlgebra o R A) :
    map contMDiff_id injective_id (Manifold.Orientation.Preserves.id o) R A x = x := by
  change Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
    (Prod.map id id) x = x
  rw [Prod.map_id, Skein.SkeinModule.map_id]
  rfl

/-- A composite of embeddings induces the composite of the homomorphisms, in the same order. -/
theorem map_comp {g : F' → F''} (hg : ContMDiff I' I'' ∞ g) (hginj : Injective g)
    (hgo : o'.Preserves o'' g) {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (hgf : o.Preserves o'' (g ∘ f)) (x : Skein.SkeinAlgebra o R A) :
    map (hg.comp hf) (hginj.comp hinj) hgf R A x = map hg hginj hgo R A (map hf hinj ho R A x) :=
  LinearMap.congr_fun (Skein.SkeinModule.map_prodMap_id_comp hg hginj hgo hf hinj ho) x

/-- Isotopic embeddings induce the same homomorphism. -/
theorem map_eq_of_isotopy {G : ℝ → F → F'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × F => G p.1 p.2)
    (hs : ∀ u, ContMDiff I I' ∞ (G u)) (hinj : ∀ u, Injective (G u))
    (ho : ∀ u, o.Preserves o' (G u)) :
    map (hs 0) (hinj 0) (ho 0) R A = map (hs 1) (hinj 1) (ho 1) R A :=
  AlgHom.toLinearMap_injective (Skein.SkeinModule.map_prodMap_id_eq_of_family hG
    (fun u _ => hinj u) (fun u _ => ho u))

/-! ### Diffeomorphisms and mapping classes -/

/-- The isomorphism of an orientation-preserving diffeomorphism has the values of the homomorphism
that the diffeomorphism induces as an embedding. -/
theorem mapEquiv_apply (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ)
    (x : Skein.SkeinAlgebra o R A) :
    mapEquiv Φ ho R A x = map Φ.contMDiff Φ.injective ho R A x :=
  rfl

/-- The inverse of the isomorphism of a diffeomorphism is induced by the inverse diffeomorphism. -/
theorem mapEquiv_symm_apply (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ)
    (ho' : o'.Preserves o Φ.symm) (x : Skein.SkeinAlgebra o' R A) :
    (mapEquiv Φ ho R A).symm x = map Φ.symm.contMDiff Φ.symm.injective ho' R A x :=
  rfl

/-- The mapping class of a diffeomorphism `Φ` acts by the isomorphism that `Φ` induces. -/
theorem mappingClassAction_mk (f : Surface.diffeoGroup o (∅ : Set F)) (Φ : F ≃ₘ^∞⟮I, I⟯ F)
    (hΦ : ∀ x, Φ x = (f : F ≃ₜ F) x) (ho : o.Preserves o Φ) :
    mappingClassAction o R A (QuotientGroup.mk f) = mapEquiv Φ ho R A := by
  obtain rfl : Φ = ⟨(f : F ≃ₜ F).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
      Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩ := Diffeomorph.ext hΦ
  rfl

/-- The mapping class of a diffeomorphism `f` sends the class of a framed link `L` to the class of
the image of `L` under `(x, t) ↦ (f x, t)`, which depends only on the isotopy class of `f`. -/
theorem mappingClassAction_mk_mk (f : Surface.diffeoGroup o (∅ : Set F))
    (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = (fun p : F × ℝ => ((f : F ≃ₜ F) p.1, p.2)) '' (L : Set (F × ℝ))) :
    mappingClassAction o R A (QuotientGroup.mk f) (Skein.SkeinModule.mk _ R A L) =
      Skein.SkeinModule.mk _ R A L' :=
  map_mk (Surface.contMDiff_of_mem_diffeoGroup f.2) (f : F ≃ₜ F).injective f.2.1.1.2.2 L L' hL

/-- The action is the only homomorphism from the mapping class group to the automorphisms of the
skein algebra under which the class of every diffeomorphism `f` sends the class of every framed
link to the class of its image under
`(x, t) ↦ (f x, t)`. -/
theorem eq_mappingClassAction (T : Surface.Mod o (∅ : Set F) →*
      (Skein.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra o R A))
    (hT : ∀ (f : Surface.diffeoGroup o (∅ : Set F))
      (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      (L' : Set (F × ℝ)) = (fun p : F × ℝ => ((f : F ≃ₜ F) p.1, p.2)) '' (L : Set (F × ℝ)) →
        T (QuotientGroup.mk f) (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) =
          Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L') :
    T = mappingClassAction o R A := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine AlgEquiv.ext fun x => ?_
  induction x using Skein.SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨L', hL'⟩ := exists_coe_eq_image (Surface.contMDiff_of_mem_diffeoGroup f.2)
      (f : F ≃ₜ F).injective f.2.1.1.2.2 L
    exact (hT f L L' hL').trans (mappingClassAction_mk_mk f L L' hL').symm
  | hadd x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | hsmul r x hx =>
    exact (map_smul _ r x).trans ((congrArg (r • ·) hx).trans (map_smul _ r x).symm)

/-- On a surface without boundary points, the class of a diffeomorphism `f` sends the class of a
system `C` of curves to the class of its image `f '' C`. -/
theorem mappingClassAction_curveClass (hF : ∀ x : F, I.IsInteriorPoint x)
    (f : Surface.diffeoGroup o (∅ : Set F)) (C : Set F) :
    mappingClassAction o R A (QuotientGroup.mk f) (Skein.curveClass o R A C) =
      Skein.curveClass o R A ((f : F ≃ₜ F) '' C) :=
  Skein.SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint
    ⟨(f : F ≃ₜ F).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
      Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩ f.2.1.1.2.2 hF C

/-! ### The inclusion of the twice-punctured disc in the plane -/

section Disc

open Skein Skein.TwicePuncturedDisc Real

/-- The homomorphism of the inclusion of the twice-punctured disc in the plane. -/
private def inclusionMap (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A →ₐ[R] SkeinAlgebra (Manifold.Orientation.euclidean 2) R A :=
  map contMDiff_subtype_val Subtype.val_injective
    ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _) R A

/-- The inclusion in the plane sends each of the loops `x₁`, `x₂`, `y` to the class of the same
framed knot in the thickened plane. -/
private theorem exists_inclusionMap_generator (i : Fin 3) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ),
      (L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
          {p | ∃ s t, |t| ≤ 1 ∧ p = ((![firstLoop, secondLoop, outerLoop] i (s, t)).1.1,
            (![firstLoop, secondLoop, outerLoop] i (s, t)).2)} ∧
        inclusionMap R A (generator R A i) = SkeinModule.mk _ R A L := by
  obtain ⟨L, hL⟩ := exists_coe_eq_image (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective ((Manifold.Orientation.euclidean 2).restrictOpens_preserves
      (Opens.interior twicePuncturedDisc))
    ⟨bandSet fun _ : Fin 1 => ![firstLoop, secondLoop, outerLoop] i, 1, _,
      IsBandFamily.fin_three isBandFamily_firstLoop isBandFamily_secondLoop isBandFamily_outerLoop
        i, rfl⟩
  refine ⟨L, hL.trans ?_, map_mk _ _ _ _ _ hL⟩
  ext x
  constructor
  · rintro ⟨_, ⟨k, s, t, ht, rfl⟩, rfl⟩
    exact ⟨s, t, ht, rfl⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨_, ⟨0, s, t, ht, rfl⟩, rfl⟩

/-- The inclusion of the twice-punctured disc in the plane induces a homomorphism which sends the
loops `x₁` and `x₂` around the two holes to the same element: in the plane they are isotopic. -/
theorem map_inclusion_generator :
    map contMDiff_subtype_val Subtype.val_injective
        ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _) R A (generator R A 0) =
      map contMDiff_subtype_val Subtype.val_injective
        ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _) R A (generator R A 1) := by
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • !₂[(4 : ℝ), 0] + p.2 :=
    (contMDiff_fst.smul contMDiff_const).add contMDiff_snd
  have hs (u : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞
      fun p : EuclideanSpace ℝ (Fin 2) => u • !₂[(4 : ℝ), 0] + p :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have h := map_eq_of_isotopy (R := R) (A := A) hG hs (fun u => add_right_injective _)
    (fun u => Manifold.Orientation.euclidean_preserves_add_left _)
  obtain ⟨L₁, h₁, e₁⟩ := exists_inclusionMap_generator (R := R) (A := A) 0
  obtain ⟨L₂, h₂, e₂⟩ := exists_inclusionMap_generator (R := R) (A := A) 1
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  have h0 := map_mk (R := R) (A := A) (hs 0) (add_right_injective _)
    (Manifold.Orientation.euclidean_preserves_add_left _) L₁ L₁ (by simp)
  refine h0.symm.trans ((AlgHom.congr_fun h _).trans (map_mk _ _ _ _ _ ?_))
  have key (s t : ℝ) : (1 : ℝ) • !₂[(4 : ℝ), 0] + (firstLoop (s, t)).1.1 =
      (secondLoop (s, t)).1.1 := by
    rw [coe_firstLoop, coe_secondLoop]
    ext k
    fin_cases k
    · simp
      ring
    · simp
  rw [h₁, h₂]
  ext x
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨_, ⟨s, t, ht, rfl⟩, Prod.ext (key s t) rfl⟩
  · rintro ⟨_, ⟨s, t, ht, rfl⟩, rfl⟩
    exact ⟨s, t, ht, Prod.ext (key s t) rfl⟩

/-- The homomorphism of an embedding need not be injective. For `A + A⁻¹ = 1` and `2 ≠ 0`, as for
the complex number `A = 1/2 + (√3/2) i`, the loops `x₁` and `x₂` have different classes in the skein
algebra of the twice-punctured disc, but the same image in that of the plane. -/
theorem not_injective_map_inclusion (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    ¬ Injective (map (o := orientation) contMDiff_subtype_val Subtype.val_injective
      ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _) R A) :=
  fun h => mk_firstLoop_ne_mk_secondLoop R A hA h2 rfl rfl (h map_inclusion_generator)

/-! ### The half-turn of the twice-punctured disc -/

/-- The isomorphism induced by the rotation by `180°` is the automorphism `σ` of the skein algebra
of the twice-punctured disc. -/
theorem mapEquiv_homothety (h : (-1 : ℝ) * -1 = 1) :
    mapEquiv (homothety (-1) h) (preserves_homothety _ _) R A = rotation R A :=
  rfl

/-- The rotation by `180°` exchanges the loops `x₁` and `x₂` around the two holes. -/
theorem mapEquiv_halfTurn_generator :
    mapEquiv halfTurn preserves_halfTurn R A (generator R A 0) = generator R A 1 := by
  have key (s t : ℝ) : (halfTurn (firstLoop (s, t)).1, (firstLoop (s, t)).2) =
      secondLoop (s + 1 / 2, t) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((halfTurn (firstLoop (s, t)).1 : Opens.interior twicePuncturedDisc) :
      EuclideanSpace ℝ (Fin 2)) = (secondLoop (s + 1 / 2, t)).1.1
    rw [coe_halfTurn, coe_firstLoop, coe_secondLoop,
      show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, cos_add_pi, sin_add_pi]
    ext k
    fin_cases k
    · simp
      ring
    · simp
  refine map_mk halfTurn.contMDiff halfTurn.injective preserves_halfTurn _ _ ?_
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨firstLoop (s - 1 / 2, t), ⟨0, s - 1 / 2, t, ht, rfl⟩, (key _ _).trans ?_⟩
    rw [sub_add_cancel]
    rfl
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨0, s + 1 / 2, t, ht, (key s t).symm⟩

/-- The homomorphism depends on the embedding: over the field with seven elements at `A = 3`, where
`A + A⁻¹ = 1`, the half-turn and the identity of the twice-punctured disc induce different
homomorphisms. -/
theorem map_halfTurn_ne_map_id :
    map halfTurn.contMDiff halfTurn.injective preserves_halfTurn (ZMod 7)
        ⟨3, 5, by decide, by decide⟩ ≠
      map contMDiff_id injective_id (Manifold.Orientation.Preserves.id orientation) (ZMod 7)
        ⟨3, 5, by decide, by decide⟩ := fun h =>
  mk_firstLoop_ne_mk_secondLoop (ZMod 7) ⟨3, 5, by decide, by decide⟩ (by decide) (by decide)
    rfl rfl ((map_id _).symm.trans ((AlgHom.congr_fun h _).symm.trans mapEquiv_halfTurn_generator))

/-- Likewise the isomorphism depends on the diffeomorphism: those of the half-turn and of the
identity are different over the field with seven elements at `A = 3`. -/
theorem mapEquiv_halfTurn_ne_mapEquiv_refl :
    mapEquiv halfTurn preserves_halfTurn (ZMod 7) ⟨3, 5, by decide, by decide⟩ ≠
      mapEquiv (Diffeomorph.refl (𝓡 2) (Opens.interior twicePuncturedDisc) ∞)
        (Manifold.Orientation.Preserves.id orientation) (ZMod 7)
        ⟨3, 5, by decide, by decide⟩ := fun h =>
  map_halfTurn_ne_map_id (AlgHom.ext fun x => AlgEquiv.congr_fun h x)

/-- The mapping class of the half-turn exchanges the loops `x₁` and `x₂`. So for `A + A⁻¹ = 1` and
`2 ≠ 0` the action of the mapping class group on the skein algebra is not trivial. -/
theorem mappingClassAction_ne_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    ∃ φ, mappingClassAction orientation R A φ (generator R A 0) = generator R A 1 ∧
      mappingClassAction orientation R A φ ≠ 1 := by
  have hmem : halfTurn.toHomeomorph ∈ Surface.diffeoGroup orientation
      (∅ : Set (Opens.interior twicePuncturedDisc)) := by
    refine ⟨⟨⟨halfTurn.contMDiff, halfTurn.symm.contMDiff, preserves_halfTurn⟩, fun x hx => ?_⟩,
      Set.image_empty _⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  have h := mappingClassAction_mk (R := R) (A := A) ⟨_, hmem⟩ halfTurn (fun _ => rfl)
    preserves_halfTurn
  refine ⟨QuotientGroup.mk ⟨_, hmem⟩, ?_, fun h1 => ?_⟩
  · rw [h]
    exact mapEquiv_halfTurn_generator
  · rw [h] at h1
    have h3 : generator R A 0 = generator R A 1 :=
      (AlgEquiv.congr_fun h1 (generator R A 0)).symm.trans mapEquiv_halfTurn_generator
    exact mk_firstLoop_ne_mk_secondLoop R A hA h2 rfl rfl h3

end Disc

/-! ### The mapping class group of the torus -/

section Torus

open Skein

/-- On the torus, the mapping class of a matrix `M` of `SL(2, ℤ)` sends the class of the curve of
slope `(p, q)` to the class of the curve whose slope is the image of `(p, q)` under `M`. -/
theorem mappingClassAction_torusCurve (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ) :
    mappingClassAction Surface.torusOrientation R A (Torus.modHom Surface.torusOrientation M)
        (curveClass Surface.torusOrientation R A (torusCurve p q)) =
      curveClass Surface.torusOrientation R A
        (torusCurve (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q)) := by
  rw [← QuantumRep.image_slDiffeo_torusCurve Surface.torusOrientation M p q]
  exact mappingClassAction_curveClass (fun x => BoundarylessManifold.isInteriorPoint) _ _

/-- The image of a coprime pair under a matrix of `SL(2, ℤ)` is coprime. -/
private theorem isCoprime_apply (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) {p q : ℤ}
    (h : IsCoprime p q) :
    IsCoprime (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rwa [Matrix.det_fin_two] at h
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * M.1 1 1 - v * M.1 1 0, v * M.1 0 0 - u * M.1 0 1, ?_⟩
  linear_combination (u * p + v * q) * hdet + huv

/-- The action of a matrix of `SL(2, ℤ)` on the threaded elements of the coprime slopes. -/
private theorem mappingClassAction_torusThreaded (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) {p q : ℤ}
    (h : IsCoprime p q) :
    mappingClassAction Surface.torusOrientation R A (Torus.modHom Surface.torusOrientation M)
        (torusThreaded R A (p, q)) =
      torusThreaded R A (M.1 0 0 * p + M.1 0 1 * q, M.1 1 0 * p + M.1 1 1 * q) := by
  rw [torusThreaded_of_isCoprime R A h, torusThreaded_of_isCoprime R A (isCoprime_apply M h)]
  exact mappingClassAction_torusCurve M p q

/-- The kernel of the action of `SL(2, ℤ)` on the skein algebra of the torus consists of the
matrices `1` and `-1`: the action of the mapping class group of the torus is neither trivial nor
faithful. -/
theorem mappingClassAction_modHom_eq_one_iff [Nontrivial R]
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    mappingClassAction Surface.torusOrientation R A (Torus.modHom Surface.torusOrientation M) = 1 ↔
      M = 1 ∨ M = -1 := by
  have h10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  have h01 : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_right
  constructor
  · intro h
    have key : ∀ {p q : ℤ}, IsCoprime p q →
        (M.1 0 0 * p + M.1 0 1 * q, M.1 1 0 * p + M.1 1 1 * q) = (p, q) ∨
          (M.1 0 0 * p + M.1 0 1 * q, M.1 1 0 * p + M.1 1 1 * q) = -(p, q) := by
      intro p q hpq
      have h1 := mappingClassAction_torusThreaded (R := R) (A := A) M hpq
      rw [h] at h1
      refine (torusThreaded_eq_iff R A ?_ ?_).1 h1
      · rintro ⟨⟩
        exact not_isCoprime_zero_zero hpq
      · intro h0
        have h2 := isCoprime_apply M hpq
        rw [Prod.mk_eq_zero] at h0
        rw [h0.1, h0.2] at h2
        exact not_isCoprime_zero_zero h2
    have k10 := key h10
    have k01 := key h01
    have k11 := key h11
    simp only [Prod.mk.injEq, Prod.neg_mk, mul_one, mul_zero, add_zero, zero_add, neg_zero]
      at k10 k01 k11
    have hM : (M.1 0 0 = 1 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = 1) ∨
        (M.1 0 0 = -1 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = -1) := by omega
    refine hM.imp (fun h => ?_) fun h => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h]
  · rintro (rfl | rfl)
    · rw [map_one, map_one]
    · have h2 : (mappingClassAction Surface.torusOrientation R A
          (Torus.modHom Surface.torusOrientation (-1))).toAlgHom =
            AlgHom.id R (SkeinAlgebra Surface.torusOrientation R A) := by
        refine AlgHom.ext_of_adjoin_eq_top (adjoin_torusThreaded_eq_top R A) ?_
        have h3 : ∀ {p q : ℤ}, IsCoprime p q →
            mappingClassAction Surface.torusOrientation R A
              (Torus.modHom Surface.torusOrientation (-1)) (torusThreaded R A (p, q)) =
                torusThreaded R A (p, q) := by
          intro p q hpq
          refine (mappingClassAction_torusThreaded (-1) hpq).trans ?_
          rw [← torusThreaded_neg R A (p, q)]
          congr 1
          simp
        rintro _ (rfl | rfl | rfl)
        · exact h3 h01
        · exact h3 h10
        · exact h3 h11
      exact AlgEquiv.ext fun x => DFunLike.congr_fun h2 x

/-- The reflection `(z, w) ↦ (z⁻¹, w)` of the torus reverses the orientation, and for `A ^ 2 ≠ 1`
no automorphism of the skein algebra sends the class of every curve of coprime slope `(p, q)` to
the class of its mirror image, the curve of slope `(-p, q)`. -/
theorem not_exists_reflection [Nontrivial R] (hA : (A : R) ^ 2 ≠ 1) :
    ¬ ∃ T : SkeinAlgebra Surface.torusOrientation R A ≃ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A,
      ∀ p q : ℤ, IsCoprime p q →
        T (curveClass Surface.torusOrientation R A (torusCurve p q)) =
          curveClass Surface.torusOrientation R A (torusCurve (-p) q) := by
  rintro ⟨T, hT⟩
  have hT' : ∀ {p q : ℤ}, IsCoprime p q →
      T (torusThreaded R A (p, q)) = torusThreaded R A (-p, q) := by
    intro p q h
    rw [torusThreaded_of_isCoprime R A h, torusThreaded_of_isCoprime R A h.neg_left]
    exact hT p q h
  have h1 : torusThreaded R A (1, 0) * torusThreaded R A (0, 1) =
      (A : R) • torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, -1) := by
    simpa using torusThreaded_mul_eq R A 1 0 0 1
  have h2 : torusThreaded R A (1, 0) * torusThreaded R A (0, 1) =
      (A : R) • torusThreaded R A (1, -1) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 1) := by
    have e1 : torusThreaded R A (-1, 0) = torusThreaded R A (1, 0) := by
      simpa using torusThreaded_neg R A (1, 0)
    have e2 : torusThreaded R A (-1, 1) = torusThreaded R A (1, -1) := by
      simpa using torusThreaded_neg R A (1, -1)
    have e3 : torusThreaded R A (-1, -1) = torusThreaded R A (1, 1) := by
      simpa using torusThreaded_neg R A (1, 1)
    have h := congrArg T h1
    rw [map_mul, map_add, map_smul, map_smul, hT' isCoprime_one_left, hT' isCoprime_one_right,
      hT' isCoprime_one_right, hT' isCoprime_one_left, neg_zero, e1, e2, e3] at h
    exact h
  obtain ⟨c, -, hc⟩ := exists_coord_torusThreaded R A
  have h3 := congrArg (c (1, 1)) (h1.symm.trans h2)
  have r1 : TorusProductToSum.IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
  have r2 : TorusProductToSum.IsRep ((1, -1) : ℤ × ℤ) := Or.inl one_pos
  simp only [map_add, map_smul, hc _ _ r1 r1, hc _ _ r1 r2] at h3
  have h4 : (A : R) = ((A⁻¹ : Rˣ) : R) := by simpa using h3
  apply hA
  rw [pow_two]
  nth_rw 2 [h4]
  exact A.mul_inv

end Torus

end

end Published2.SkeinAlgebra.Sanity
