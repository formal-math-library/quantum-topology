/-
Tests for the pull-back and the restriction of spin structures.
-/
import Canon.Lemmas.Links2.SpinStructure.PuncturedPlane
import Canon.Published2.SpinStructure.Pullback

/-!
# Tests for the pull-back and the restriction of spin structures

* the value of the pull-back on a loop of frames, and its behaviour under the first cohomology
  group;
* the pull-back is the one of `Manifold.GeneralisedSpinStructure.IsPullback`;
* the restriction to an open subset has the values of the spin structure; the spin structure of the
  plane restricts to one of the two of the punctured plane, and the other is no restriction;
* preserving spin structures on a set: for the whole manifold it is the pull-back, it passes to
  smaller sets, and the identity preserves a spin structure and a changed one exactly where the
  class that changes it vanishes.
-/

namespace Published2.SpinStructure.PullbackSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}

/-- Value. The pull-back takes on a loop of frames the value of the spin structure on the image of
the loop. -/
theorem pullback_apply_loop (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB o' (differential hf hc h p₀)) {γ : C(Circle, OrientedFrameBundle o)}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    {g' : FundamentalGroup (OrientedFrameBundle o') (differential hf hc h p₀)}
    (hg : FundamentalGroup.RepresentsLoop g γ)
    (hg' : FundamentalGroup.RepresentsLoop g' ((differential hf hc h).comp γ)) :
    (pullback hf hc h σ).1 g = σ.1 g' :=
  FundamentalGroup.RepresentsLoop.map_eq σ.1 (hg.map (differential hf hc h)) hg'

/-- Property. Changing the spin structure by a class of the first cohomology group changes the
pull-back by the pull-back of the class. -/
theorem pullback_twist (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB o' (differential hf hc h p₀))
    (α : FundamentalGroup M' (f (projection o p₀)) →* ℤˣ) :
    pullback hf hc h (σ.twist α) = (pullback hf hc h σ).twist
      (α.comp (FundamentalGroup.map (⟨f, hc.continuous⟩ : C(M, M')) (projection o p₀))) := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  have h1 := FundamentalGroup.map_comp_apply OrientedFrameBundle.proj (differential hf hc h) p₀ g
  have h2 := FundamentalGroup.map_comp_apply (⟨f, hc.continuous⟩ : C(M, M'))
    OrientedFrameBundle.proj p₀ g
  exact congrArg (fun x => σ.1 (FundamentalGroup.map (differential hf hc h) p₀ g) * α x)
    (h1.symm.trans h2)

end Pullback

section SameModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] [ConnectedSpace M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}
  {p₀ : OrientedFrameBundle o} {p₀' : OrientedFrameBundle o'}

/-- Link. On the whole manifold, preserving spin structures is the relation of a spin structure to
its pull-back that the library has for generalised spin structures. -/
theorem isSpinPreservingOn_univ_iff (σ : SpinStructureB o p₀) (σ' : SpinStructureB o' p₀')
    (f : M → M') : IsSpinPreservingOn σ σ' f Set.univ ↔
      GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ f σ' :=
  ⟨fun h γ => h γ fun _ => Set.mem_univ _, fun h γ _ => h γ⟩

/-- Property. Preserving spin structures passes to smaller sets. -/
theorem isSpinPreservingOn_mono {σ : SpinStructureB o p₀} {σ' : SpinStructureB o' p₀'} {f : M → M'}
    {U V : Set M} (h : IsSpinPreservingOn σ σ' f U) (hV : V ⊆ U) : IsSpinPreservingOn σ σ' f V :=
  fun γ hγ => h γ fun z => hV (hγ z)

/-- Property. A map preserves a spin structure and its pull-back. -/
theorem isSpinPreservingOn_pullback (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (σ : SpinStructureB o' (differential hf hc rfl p₀)) (U : Set M) :
    IsSpinPreservingOn (pullback hf hc rfl σ) σ f U := fun γ _ =>
  ⟨(differential hf hc rfl).comp γ, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ hg hg' =>
    pullback_apply_loop hf hc rfl σ hg hg'⟩

/-- Link. The pull-back is one in the sense of generalised spin structures. -/
theorem isPullback_pullback (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (σ : SpinStructureB o' (differential hf hc rfl p₀)) :
    GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) (pullback hf hc rfl σ) f σ :=
  (isSpinPreservingOn_univ_iff _ _ _).1 (isSpinPreservingOn_pullback hf hc σ _)

/-- Value. The identity preserves a spin structure and the one changed by a class `α` of the first
cohomology group on a set exactly when `α` vanishes on the loops of frames over the set. -/
theorem isSpinPreservingOn_twist_iff (σ : SpinStructureB o p₀)
    (α : FundamentalGroup M (projection o p₀) →* ℤˣ) (U : Set M) :
    IsSpinPreservingOn σ (σ.twist α) id U ↔ ∀ γ : C(Circle, OrientedFrameBundle o),
      (∀ z, projection o (γ z) ∈ U) → ∀ g, FundamentalGroup.RepresentsLoop g γ →
        α (FundamentalGroup.map (projection o) p₀ g) = 1 := by
  have hid : ∀ γ γ' : C(Circle, OrientedFrameBundle o),
      OrientedFrameBundle.IsImageLoop id γ γ' ↔ γ' = γ := fun γ γ' =>
    ⟨fun h => ContinuousMap.ext fun z => Subtype.ext (Prod.ext (h z).1 (funext fun i => by
      rw [(h z).2, tangentMap_id]; rfl)), by
        rintro rfl z
        exact ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩⟩
  refine ⟨fun h γ hγ g hg => ?_, fun h γ hγ => ⟨γ, (hid γ γ).2 rfl, fun g g' hg hg' => ?_⟩⟩
  · obtain ⟨γ', h1, h2⟩ := h γ hγ
    obtain rfl := (hid γ γ').1 h1
    exact left_eq_mul.1 (h2 g g hg hg)
  · refine (FundamentalGroup.RepresentsLoop.map_eq σ.1 hg hg').trans ?_
    exact ((congrArg (σ.1 g' * ·) (h γ hγ g' hg')).trans (mul_one _)).symm

end SameModel

section Restrict

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M}

/-- Property. The inclusion of an open subset preserves the restriction of a spin structure and the
spin structure. -/
theorem isSpinPreservingOn_restrict (U : TopologicalSpace.Opens M) [ConnectedSpace U]
    {p₀ : OrientedFrameBundle (ManifoldOrientation.restrict o U)}
    (σ : SpinStructureB o (differential (ManifoldOrientation.preserves_restrict o U)
      contMDiff_subtype_val rfl p₀)) :
    IsSpinPreservingOn (restrict U σ) σ Subtype.val Set.univ :=
  isSpinPreservingOn_pullback _ _ σ _

end Restrict

section PuncturedPlane

variable {w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
  {p₀ : OrientedFrameBundle (ManifoldOrientation.restrict
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)}

/-- Example. The restriction of a spin structure of the plane to the punctured plane is `1` on a
frame that is carried around the origin without being turned. -/
theorem restrict_puncturedPlane_apply
    (σ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl p₀))
    (q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w))
    {γ : C(Circle, OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane))}
    (hγ : ∀ z, differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val rfl
      (γ z) = constantFraming q (unitCircle z : ℂ)) {g}
    (hg : FundamentalGroup.RepresentsLoop g γ) : (restrict puncturedPlane σ).1 g = 1 := by
  have h1 : (differential (ManifoldOrientation.preserves_restrict _ _) contMDiff_subtype_val
      rfl).comp γ = (constantFraming q).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedPlane, ℂ)).comp unitCircle) :=
    ContinuousMap.ext hγ
  exact apply_constantFraming σ _ (h1 ▸ hg.map _)

/-- Non-example. The punctured plane has a spin structure that is not the restriction of one of the
plane. -/
theorem exists_forall_restrict_ne :
    ∃ τ : SpinStructureB (ManifoldOrientation.restrict
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane) p₀,
      ∀ σ, restrict puncturedPlane σ ≠ τ := by
  obtain ⟨σ₀, -, h0⟩ := existsUnique_vectorSpace (differential
    (ManifoldOrientation.preserves_restrict (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)
    contMDiff_subtype_val rfl p₀)
  obtain ⟨τ, hτ⟩ := exists_ne_puncturedPlane (restrict puncturedPlane σ₀)
  exact ⟨τ, fun σ => h0 σ trivial ▸ hτ.symm⟩

end PuncturedPlane

end Published2.SpinStructure.PullbackSanity
