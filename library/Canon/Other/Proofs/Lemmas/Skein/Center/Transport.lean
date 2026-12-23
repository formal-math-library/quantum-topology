import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The data of the centre theorem under diffeomorphisms

An orientation preserving diffeomorphism carries peripheral loops to peripheral loops and even
simple diagrams to even ones. So the isomorphisms of skein algebras it induces carry peripheral
skeins, even skeins and Chebyshev–Frobenius homomorphisms to the same kind, and a description of
the centre by them passes from one surface to the other.

## Main results

* `Canon.SkeinAlgebra.center_eq_adjoin_of_diffeomorph`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}

variable {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
  (hfo : IsOrientationPreserving o o' f) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)

/-- The homeomorphism under a diffeomorphism given by a smooth map and a smooth inverse. -/
private def transportHomeomorph : F ≃ₜ F' where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg
  continuous_toFun := hf.continuous
  continuous_invFun := hg.continuous

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
include hf hg hgf hfg in
/-- The image of a peripheral loop is peripheral. -/
theorem SimpleClosedCurve.IsPeripheral.of_image {γ : SimpleClosedCurve I F}
    {γ' : SimpleClosedCurve J F'} (h : γ.IsPeripheral) (hγ : ∀ t, γ' t = f (γ t)) :
    γ'.IsPeripheral := by
  obtain ⟨e, he, hr⟩ := h
  refine ⟨f ∘ e, (transportHomeomorph hf hg hgf hfg).isClosedEmbedding.comp he, ?_⟩
  rw [image_comp, hr, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg Set.range (funext fun t => (hγ t).symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
include hf hg hgf hfg in
/-- A curve whose image bounds a disc bounds one. -/
theorem SimpleClosedCurve.BoundsDisc.of_image {γ : SimpleClosedCurve I F}
    {γ' : SimpleClosedCurve J F'} (h : γ'.BoundsDisc) (hγ : ∀ t, γ' t = f (γ t)) :
    γ.BoundsDisc := by
  obtain ⟨e, he, hr⟩ := h
  refine ⟨g ∘ e, (transportHomeomorph hf hg hgf hfg).symm.isEmbedding.comp he, ?_⟩
  rw [image_comp, hr, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg Set.range (funext fun t => (congrArg g (hγ t)).trans (hgf _))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
include hf hg hgf hfg in
/-- Curves are transverse when their images are. -/
theorem SimpleClosedCurve.IsTransverse.of_image {γ δ : SimpleClosedCurve I F}
    {γ' δ' : SimpleClosedCurve J F'} (h : γ'.IsTransverse δ') (hγ : ∀ t, γ' t = f (γ t))
    (hδ : ∀ t, δ' t = f (δ t)) : γ.IsTransverse δ := by
  have hv : ∀ (c : SimpleClosedCurve I F) (c' : SimpleClosedCurve J F'),
      (∀ t, c' t = f (c t)) → ∀ u, c'.velocity u = differential I J f (c u) (c.velocity u) :=
    fun c c' hc u => by
    show mfderiv 𝓘(ℝ, ℝ) J c'.toFun u (1 : ℝ) = _
    rw [show c'.toFun = f ∘ c.toFun from funext hc,
      mfderiv_comp u (hf.mdifferentiable (by simp) _)
        (c.contMDiff_toFun.mdifferentiable (by simp) _)]
    rfl
  intro s t hst
  have h' := h s t (by rw [hγ, hδ, hst])
  rw [hv γ γ' hγ, hv δ δ' hδ, show δ t = γ s from hst.symm] at h'
  have hb := differential_bijective_of_inverse hf hg hgf hfg (γ s)
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image] at h'
  exact Submodule.map_injective_of_injective hb.1
    (h'.trans (Submodule.map_top _ |>.trans (LinearMap.range_eq_top.2 hb.2)).symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
include hf hg hgf hfg in
/-- The image of an even diagram is an even diagram. -/
theorem SimpleDiagram.IsEven.exists_image {D : SimpleDiagram I F} (hD : D.IsEven) :
    ∃ D' : SimpleDiagram J F', D'.IsEven ∧ ∃ h : D'.numComponents = D.numComponents,
      ∀ i t, D'.component i t = f (D.component (Fin.cast h i) t) := by
  choose c hc using fun i => (D.component i).exists_image hf hg hgf
  have hrange : ∀ i, (c i).range = f '' (D.component i).range := fun i => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext (hc i))
  have hfinj : Function.Injective f := Function.LeftInverse.injective hgf
  refine ⟨⟨D.numComponents, c, fun i j hij => ?_, fun i hb =>
    D.not_boundsDisc i (hb.of_image hf hg hgf hfg (hc i))⟩, fun β hβ => ?_, rfl, fun i => hc i⟩
  · show Disjoint (c i).range (c j).range
    rw [hrange, hrange]
    exact (Set.disjoint_image_iff hfinj).2 (D.disjoint hij)
  · obtain ⟨β₀, hβ₀⟩ := β.exists_image hg hf hfg
    have hβ' : ∀ t, β t = f (β₀ t) := fun t => by rw [hβ₀, hfg]
    have hr : β.range = f '' β₀.range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg Set.range (funext hβ')
    have := hD β₀ fun i => (hβ i).of_image hf hg hgf hfg (hc i) hβ'
    rw [SimpleDiagram.support] at this ⊢
    rw [show (⋃ i, (c i).range) = f '' ⋃ i, (D.component i).range by
      rw [image_iUnion]; exact iUnion_congr hrange, hr, ← image_inter hfinj,
      ncard_image_of_injective _ hfinj]
    exact this

namespace SkeinAlgebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The isomorphism of a diffeomorphism carries the skein of a curve to that of its image. -/
theorem mapEquiv_skein {γ : SimpleClosedCurve I F} {γ' : SimpleClosedCurve J F'}
    (hγ : ∀ t, γ' t = f (γ t)) :
    mapEquiv R A hf hg hfo hgf hfg (γ.skein o R A) = γ'.skein o' R A :=
  map_mk_flatLift R A hf (Function.LeftInverse.injective hgf) hfo γ γ' hγ

/-- The isomorphism of a diffeomorphism carries peripheral skeins to peripheral skeins. -/
theorem mapEquiv_image_peripheralSkeins :
    mapEquiv R A hf hg hfo hgf hfg '' peripheralSkeins o R A = peripheralSkeins o' R A := by
  ext y
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    obtain ⟨γ', hγ'⟩ := γ.exists_image hf hg hgf
    exact ⟨γ', hγ.of_image hf hg hgf hfg hγ', (mapEquiv_skein hf hg hfo hgf hfg R A hγ').symm⟩
  · rintro ⟨γ', hγ', rfl⟩
    obtain ⟨γ, hγ⟩ := γ'.exists_image hg hf hfg
    exact ⟨_, ⟨γ, hγ'.of_image hg hf hfg hgf hγ, rfl⟩,
      mapEquiv_skein hf hg hfo hgf hfg R A fun t => by rw [hγ, hfg]⟩

/-- The isomorphism of a diffeomorphism carries even skeins to even skeins. -/
theorem mapEquiv_mem_evenSkeins {x : SkeinAlgebra o R A} (hx : x ∈ evenSkeins o R A) :
    mapEquiv R A hf hg hfo hgf hfg x ∈ evenSkeins o' R A := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    obtain ⟨D', hD', hn, hc⟩ := hD.exists_image hf hg hgf hfg
    refine Submodule.subset_span ⟨D', hD', ?_⟩
    obtain ⟨n, c, hdisj, hnb⟩ := D'
    obtain rfl : n = D.numComponents := hn
    simp only [SimpleDiagram.mk_flatLift_eq_prod, map_list_prod, List.map_ofFn]
    exact congrArg (fun l => List.prod (List.ofFn l))
      (funext fun i => (mapEquiv_skein hf hg hfo hgf hfg R A (hc i)).symm)

/-- The isomorphism of a diffeomorphism carries the even skeins onto the even skeins. -/
theorem mapEquiv_image_evenSkeins :
    mapEquiv R A hf hg hfo hgf hfg '' (evenSkeins o R A : Set (SkeinAlgebra o R A)) =
      evenSkeins o' R A := by
  refine subset_antisymm ?_ fun y hy => ⟨_, mapEquiv_mem_evenSkeins hg hf
    (hfo.of_inverse hf hg hfg) hfg hgf R A hy, (mapEquiv R A hf hg hfo hgf hfg).apply_symm_apply y⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mapEquiv_mem_evenSkeins hf hg hfo hgf hfg R A hx

include hf hg hfo hgf hfg in
/-- **The centre theorem is invariant under diffeomorphisms**: where the centre is generated by
the image of each Chebyshev–Frobenius homomorphism on a set of skeins preserved by diffeomorphisms
and the peripheral skeins, it is so on a diffeomorphic surface. -/
theorem center_eq_adjoin_of_diffeomorph {ε ζ : Rˣ} {m : ℕ} {P : Prop}
    (s : Set (SkeinAlgebra o R ε)) (s' : Set (SkeinAlgebra o' R ε))
    (hs : mapEquiv R ε hf hg hfo hgf hfg '' s = s')
    (h' : ∀ Ch : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ, IsChebyshevThreading m Ch → P →
      Subalgebra.center R (SkeinAlgebra o' R ζ) =
        Algebra.adjoin R (Ch '' s' ∪ peripheralSkeins o' R ζ))
    {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ} (hCh : IsChebyshevThreading m Ch) (hP : P) :
    Subalgebra.center R (SkeinAlgebra o R ζ) =
      Algebra.adjoin R (Ch '' s ∪ peripheralSkeins o R ζ) := by
  set Φ := fun u : Rˣ => mapEquiv R u hf hg hfo hgf hfg
  have hconj : IsChebyshevThreading m
      (((Φ ζ).toAlgHom.comp Ch).comp (Φ ε).symm.toAlgHom) := fun γ' => by
    obtain ⟨γ, hγ⟩ := γ'.exists_image hg hf hfg
    have hγ' : ∀ t, γ' t = f (γ t) := fun t => by rw [hγ, hfg]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← mapEquiv_skein hf hg hfo hgf hfg R ε hγ',
      ← mapEquiv_skein hf hg hfo hgf hfg R ζ hγ',
      show (Φ ε).symm.toAlgHom (mapEquiv R ε hf hg hfo hgf hfg (γ.skein o R ε)) = γ.skein o R ε from
        (Φ ε).symm_apply_apply _, hCh γ]
    exact (Polynomial.aeval_algHom_apply (Φ ζ).toAlgHom _ _).symm
  have hc := h' _ hconj hP
  refine Subalgebra.map_injective (f := (Φ ζ).toAlgHom) (Φ ζ).injective ?_
  rw [AlgHom.map_adjoin, image_union]
  have himg : (Φ ζ).toAlgHom '' (Ch '' s) =
      ((Φ ζ).toAlgHom.comp Ch).comp (Φ ε).symm.toAlgHom '' s' := by
    rw [← hs, ← image_comp, ← image_comp]
    exact image_congr fun x _ => by simp [Φ]
  have hper : (Φ ζ).toAlgHom '' peripheralSkeins o R ζ = peripheralSkeins o' R ζ :=
    mapEquiv_image_peripheralSkeins hf hg hfo hgf hfg R ζ
  rw [himg, hper, ← hc]
  ext y
  simp only [Subalgebra.mem_map, Subalgebra.mem_center_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    obtain ⟨z, rfl⟩ := (Φ ζ).surjective z
    show Φ ζ z * Φ ζ x = Φ ζ x * Φ ζ z
    rw [← map_mul, ← map_mul, hx z]
  · intro hy
    refine ⟨(Φ ζ).symm y, fun z => (Φ ζ).injective ?_, (Φ ζ).apply_symm_apply y⟩
    simp [hy (Φ ζ z)]

end SkeinAlgebra

end Canon

end
