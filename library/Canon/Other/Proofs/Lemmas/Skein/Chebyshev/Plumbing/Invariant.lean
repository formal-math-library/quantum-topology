import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoreTransport
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze

/-!
# Plumbings on sets of the punctured torus kept by the pushes

A map given near `K × {1/2}`, where the compact set `K` contains the axes and is kept by every
push, yields an embedding of the whole thickened punctured torus. On links over `K` it is isotopic
to the given map after scaling the heights towards the middle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Real

namespace Canon.Skein.Plumbing

open Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

/-- The scaling of the heights by the factor `d` towards the middle. -/
def flatten (d : ℝ) (x : punctured × openUnitInterval) : punctured × openUnitInterval :=
  (x.1, squeezeHeight d 1 x.2)

/-- The heights scaled by `d` are `1/2 + d (t - 1/2)`. -/
lemma coe_flatten {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (x : punctured × openUnitInterval) :
    ((flatten d x).2 : ℝ) = 1 / 2 + d * ((x.2 : ℝ) - 1 / 2) := by
  rw [flatten, coe_squeezeHeight hd, smoothTransition.one]
  ring

/-- Push at time `s` on the surface and scale the heights by `d`. -/
def pushFlatten (P : Push) (d s : ℝ) (x : punctured × openUnitInterval) :
    punctured × openUnitInterval :=
  (P.onPunctured s x.1, squeezeHeight d 1 x.2)

lemma contMDiff_pushFlatten (P : Push) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    ContMDiff (𝓘(ℝ).prod torusModel) torusModel ∞
      fun p : ℝ × (punctured × openUnitInterval) => pushFlatten P d p.1 p.2 := by
  refine (P.contMDiff_onPunctured.comp
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk ?_
  rw [Skein.contMDiff_iff_val]
  simp only [fun p : ℝ × (punctured × openUnitInterval) => coe_squeezeHeight hd 1 p.2.2]
  exact (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).contMDiff.comp
      (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd))

lemma pushFlatten_injective (P : Push) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    Injective (pushFlatten P d s) := fun x y h => by
  refine Prod.ext (P.onPunctured_injective s (congrArg Prod.fst h)) (Subtype.ext ?_)
  have := congrArg Subtype.val (congrArg Prod.snd h)
  simp only [pushFlatten, coe_squeezeHeight hd, add_right_inj] at this
  simpa using mul_left_cancel₀ (squeezeHeight_factor_mem hd 1).1.ne' this

lemma isOrientationPreserving_pushFlatten (P : Push) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (thickeningOrientation puncturedOrientation) (pushFlatten P d s) := by
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (squeezeHeight d 1) := by
    rw [Skein.contMDiff_iff_val]
    simp only [fun t => coe_squeezeHeight hd 1 t]
    exact (contDiff_const.add (contDiff_const.mul
      (contDiff_id.sub contDiff_const))).contMDiff.comp contMDiff_subtype_val
  have hsd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (squeezeHeight d 1) := hs.mdifferentiable (by simp)
  exact (P.isOrientationPreserving_onPunctured s).prodMap
    (isOrientationPreserving_affineHeight (squeezeHeight_factor_mem hd 1).1
      (d := (smoothTransition 1 * (1 - d)) / 2)
      (fun t => by rw [coe_squeezeHeight hd]; ring) hsd)
    ((P.contMDiff_onPunctured_time s).mdifferentiable (by simp)) hsd

lemma pushFlatten_zero (P : Push) (d : ℝ) : pushFlatten P d 0 = flatten d :=
  funext fun x => Prod.ext (P.onPunctured_zero x.1) rfl

/-- **Plumbing over an invariant set.** Let `Φ₀` be smooth near `K × {1/2}`, injective on it and
orientation preserving at its points. Then for some `d ∈ (0, 1]` there is an orientation preserving
embedding `Φ` of the thickened punctured torus such that for every link `L` over `K`, `Φ(L)` is
isotopic to any link with the framed points of the image of `L` under `Φ₀` after scaling the
heights by `d`. -/
theorem exists_embedding_of_invariant {Φ₀ : punctured × openUnitInterval → M}
    {O : Set (punctured × openUnitInterval)} {K : Set punctured} (hK : IsCompact K)
    (hA : axes ⊆ K) (hinv : ∀ (P : Push) (s : ℝ), MapsTo (P.onPunctured s) K K)
    (hO : IsOpen O) (hKO : K ×ˢ {middleHeight} ⊆ O) (hsmooth : ContMDiffOn torusModel I ∞ Φ₀ O)
    (hinj : InjOn Φ₀ (K ×ˢ {middleHeight}))
    (hpos : ∀ x ∈ K ×ˢ ({middleHeight} : Set openUnitInterval),
      PreservesOrientationAt (thickeningOrientation puncturedOrientation) o Φ₀ x) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ (Φ : punctured × openUnitInterval → M)
      (hΦ : ContMDiff torusModel I ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation) o Φ),
      ∀ L : FramedLink torusModel (punctured × openUnitInterval), L.image ⊆ Prod.fst ⁻¹' K →
        ∀ L' : FramedLink I M, L'.support =
            tangentMap torusModel I Φ₀ '' (tangentMap torusModel torusModel (flatten d) ''
              L.support) →
          (L.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic L' := by
  obtain ⟨W₁, hW₁, hKW₁, hW₁O, hW₁inj, hW₁pos⟩ := exists_isOpen_injOn_preservesOrientationAt
    (hK.prod isCompact_singleton) hO hKO (hsmooth.of_le (by simp)) hinj hpos
  have hfW : ContMDiffOn torusModel I ∞ Φ₀ W₁ := hsmooth.mono hW₁O
  have himmW : ∀ x ∈ W₁, Injective (mfderiv torusModel I Φ₀ x) := fun x hx =>
    (hW₁pos x hx).bijective.injective
  obtain ⟨U, V, hU, hV, hKU, hmV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW₁ hKW₁
  obtain ⟨P, hP⟩ := exists_push_into hU (hA.trans hKU)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV middleHeight (hmV rfl)
  set d := min ε 1
  have hd : d ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε zero_lt_one, min_le_right _ _⟩
  have hh : ∀ t, squeezeHeight d 1 t ∈ V := fun t => hεV <| by
    show dist ((squeezeHeight d 1 t : openUnitInterval) : ℝ) (middleHeight : ℝ) < ε
    rw [coe_squeezeHeight hd, smoothTransition.one, Real.dist_eq,
      show (middleHeight : ℝ) = 1 / 2 from rfl,
      show 1 / 2 + (1 - 1 * (1 - d)) * ((t : ℝ) - 1 / 2) - 1 / 2 = d * ((t : ℝ) - 1 / 2) by ring,
      abs_mul, abs_of_pos hd.1]
    have h2 : |(t : ℝ) - 1 / 2| < 1 := abs_lt.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    nlinarith [min_le_left ε 1, hd.1]
  set S := pushFlatten P d
  have hS := contMDiff_pushFlatten P hd
  have hSs : ∀ s, ContMDiff torusModel torusModel ∞ (S s) := fun s =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have hS1 : ∀ x, S 1 x ∈ W₁ := fun x => hUV ⟨hP x.1, hh x.2⟩
  have hΦ : ContMDiff torusModel I ∞ (Φ₀ ∘ S 1) := fun x =>
    (hfW.contMDiffAt (hW₁.mem_nhds (hS1 x))).comp x (hSs 1 x)
  have hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation) o (Φ₀ ∘ S 1) :=
    fun x => PreservesOrientationAt.comp (hW₁pos _ (hS1 x))
      (isOrientationPreserving_pushFlatten P hd 1 x)
      ((hfW.contMDiffAt (hW₁.mem_nhds (hS1 x))).mdifferentiableAt (by simp))
      ((hSs 1).mdifferentiableAt (by simp))
  refine ⟨d, hd, Φ₀ ∘ S 1, hΦ, fun x y h => pushFlatten_injective P hd 1
    (hW₁inj (hS1 x) (hS1 y) h), hΦo, fun L hL L' hL' => ?_⟩
  have hmem : ∀ s i t, (tangentMap torusModel torusModel (S s) (L.band i t)).proj ∈ W₁ :=
    fun s i t => hUV ⟨hKU (hinv P s (hL (L.proj_band_mem_image i t))), hh _⟩
  have hband : ∀ s, IsFramedLinkBand fun i t => tangentMap torusModel I Φ₀
      (tangentMap torusModel torusModel (S s) (L.band i t)) := fun s =>
    isFramedLinkBand_mapOn (L.isFramedLinkBand_tangentMap (hSs s) (pushFlatten_injective P hd s)
      (isOrientationPreserving_pushFlatten P hd s).injective_mfderiv) hW₁ hfW hW₁inj himmW (hmem s)
  let Q : FramedLink I M := ⟨_, _, hband 0⟩
  have hstep : Q.IsotopyStep (L.map hΦ (fun x y h => pushFlatten_injective P hd 1
      (hW₁inj (hS1 x) (hS1 y) h)) hΦo.injective_mfderiv) := by
    refine ⟨Equiv.refl _, fun _ => false, fun i p => tangentMap torusModel I Φ₀
      (tangentMap torusModel torusModel (S p.1) (L.band i p.2)), fun i p => ?_, hband,
      fun i t => rfl, fun i t => ?_⟩
    · have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) torusModel.tangent ∞
          fun p : ℝ × ℝ => tangentMap torusModel torusModel (S p.1) (L.band i p.2) :=
        (contMDiff_tangentMap_family hS).comp ((contDiff_fst.contMDiff).prodMk
          ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
      exact (contMDiffAt_tangentMap hW₁ hfW (hmem p.1 i p.2)).comp p (hf p)
    · exact (tangentMap_comp_at _
        ((hfW.contMDiffAt (hW₁.mem_nhds (hmem 1 i t))).mdifferentiableAt (by simp))
        ((hSs 1).mdifferentiableAt (by simp))).symm
  refine .trans _ _ _ (.symm _ _ (.rel _ _ hstep)) (FramedLink.isIsotopic_of_support_eq ?_)
  rw [hL']
  simp only [FramedLink.support, Q, image_iUnion, ← range_comp, S, pushFlatten_zero]
  rfl

end Canon.Skein.Plumbing

end
