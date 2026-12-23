import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.Skein.Threading.FramingHomotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryPresentation

/-!
# The value of a surgered pair against that of the pair with coloured cores

For presentations as in `exists_surgeryPresentation` the functional of the surgered manifold on a
link off the tubes is a power of `η` and of `κ` times that of the manifold on the link beside the
cores of the tubes threaded with the Kirby colour: both are one bracket.

## Main results

* `Canon.SpatialFramedLink.IsPresentationFunctional.apply_surgery_threadEach`, and
  `Canon.SpatialFramedLink.IsPresentationFunctional.apply_surgery` for a link itself
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein (levelKirbyColour)
open Skein.SpaceBracket (spaceBracket)

/-- Squeezing a tube carries the vector `(0, 1)` at the core to `(0, δ)`. -/
theorem fderiv_squeeze_core {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) (0, 1) = (0, (δ : ℂ)) := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) :=
    ((isLocalDiffeomorphAt_squeeze hδ (t, 0)).mdifferentiableAt (by simp)).differentiableAt
  exact ((hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp)
    (by simp)).congr_deriv (by simp)).unique
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_squeeze_ofReal hδ))

/-- The normalisations of two brackets of which one has `n` more components. -/
private theorem normalisation_add {η κ B : ℂ} (hκ : κ ≠ 0) {k m n : ℕ} (hk : k = m + n)
    (s s' : ℤ) :
    η ^ (1 + k) * κ ^ (-s') * B = η ^ n * κ ^ (s - s') * (η ^ (1 + m) * κ ^ (-s) * B) := by
  rw [hk, ← Nat.add_assoc, pow_add, show -s' = s - s' + -s by ring, zpow_add₀ hκ]
  ring

namespace SpatialFramedLink.IsPresentationFunctional

variable {p : ℕ} {a : ℂˣ} {M N : ClosedOrientedManifold 3} {n : ℕ}
  {θ : Fin n → ℝ × ℂ → M.carrier} {ρ : Fin n → ℝ × ℂ → N.carrier} {φ : M.carrier → N.carrier}
  {F T : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M.carrier} {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {σT : Fin T.numComponents → ℝ × ℂ → N.carrier} {δ δ₂ : ℝ}
  {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} {Φ' : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ}

/-- The functional of a surgery on a threaded link off the tubes is, up to powers of `η` and `κ`,
that of the manifold on the link beside the cores threaded with the Kirby colour. -/
theorem apply_surgery_threadEach (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (H : IsSurgeryExchange M.orientation N.orientation θ ρ φ)
    (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents) (hδ : 0 < δ) (hδ₂ : 0 < δ₂)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hF : ∀ i t, F.framing i t = Link.tubeVector τ i t)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hT : ∀ c t, T.framing c t = Link.tubeVector τT c t)
    (gT : T.toLink.IsSurgeryGluing N.orientation τT (φ ∘ ψ) σT)
    (hinl : ∀ i q, τT (e (.inl i)) q = τ i (q.1, squeeze δ₂ q.2))
    (hinr : ∀ j q, ψ (toSphereThree (τT (e (.inr j)) q)) = θ j (q.1, squeeze δ q.2))
    (hout : ∀ q ∉ T.toLink.sphereImage, q ∉ F.toLink.sphereImage ∧ ψ q ∉ tubeCores θ)
    (hΦ : F.IsPresentationFunctional ψ p Φ) (hΦ' : T.IsPresentationFunctional (φ ∘ ψ) p Φ')
    (K : FramedLink (𝓡 3) M.carrier)
    (hK : ∀ i t, ∃ x ∉ T.toLink.image, ψ (toSphereThree x) = (K.band i t).proj)
    (C : FramedLink (𝓡 3) M.carrier) (ec : Fin n ≃ Fin C.numComponents)
    (hC : ∀ j t, C.band (ec j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hd : Disjoint K.image C.image)
    (K' : FramedLink (𝓡 3) N.carrier) (ek : Fin K.numComponents ≃ Fin K'.numComponents)
    (hK' : ∀ i t, K'.band (ek i) t = tangentMap (𝓡 3) (𝓡 3) φ (K.band i t))
    (P : Fin K.numComponents → ℂ[X]) :
    Φ' (SkeinModule.threadEach N.orientation a K' (P ∘ ek.symm)) =
      LinkDiagram.so3Eta p a ^ n * LinkDiagram.bhmvKappa p a ^
          (IntegralForm.signature F.linkingMatrix - IntegralForm.signature T.linkingMatrix) *
        Φ (SkeinModule.threadEach M.orientation a (K.union C hd)
          (Fin.append P fun _ => levelKirbyColour a p)) := by
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have hto := toSphereThree_injective
  have houtF : ∀ x ∉ T.toLink.image, x ∉ F.toLink.image := fun x hx hm =>
    (hout _ fun h => hx (hto.mem_set_image.1 h)).1 (mem_image_of_mem _ hm)
  have hψd : ∀ x ∉ F.toLink.image, MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x :=
    fun x hx => ((g.exterior_localDiffeomorph _ fun h => hx
        (hto.mem_set_image.1 h)).mdifferentiableAt
      (by simp)).comp x (hd₀ x)
  -- the link read in space
  obtain ⟨R₀, ι₀, hR₀, hι₀⟩ := g.exists_reading K fun i t =>
    let ⟨x, hx, hxy⟩ := hK i t
    ⟨x, houtF x hx, hxy⟩
  have hR₀T : ∀ k t, (R₀.band k t).proj ∉ T.toLink.image := fun k t => by
    obtain ⟨i, rfl⟩ := ι₀.surjective k
    obtain ⟨x, hx, hxy⟩ := hK i t
    have h : ψ (toSphereThree (R₀.band (ι₀ i) t).proj) = ψ (toSphereThree x) :=
      ((congrArg Bundle.TotalSpace.proj (hι₀ i t)).symm.trans hxy.symm)
    rwa [hto (g.exterior_injective
      (fun hm => hR₀.notMem_of_mem_left (R₀.proj_band_mem_image _ _) (hto.mem_set_image.1 hm))
      (fun hm => houtF x hx (hto.mem_set_image.1 hm)) h)]
  have hR₀' : Disjoint R₀.image T.toFramedLink.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hR₀T k t (T.image_toFramedLink ▸ hx')
  -- the surgered side
  have hφd : ∀ k t, MDifferentiableAt (𝓡 3) (𝓡 3) φ
      ((ψ ∘ toSphereThree) (R₀.band k t).proj) := fun k t =>
    (H.isLocalDiffeomorphAt _
      (hout _ fun h => hR₀T k t (hto.mem_set_image.1 h)).2).mdifferentiableAt (by simp)
  have h' := hΦ'.apply_threadEach_of_band_eq gT R₀ hR₀' K' (ek.symm.trans ι₀) (fun k t => by
    obtain ⟨i, rfl⟩ := ek.surjective k
    rw [hK', hι₀, Equiv.trans_apply, ek.symm_apply_apply]
    exact (tangentMap_comp_at (f := ψ ∘ toSphereThree) (g := φ) _ (hφd _ t)
      (hψd _ (hR₀.notMem_of_mem_left (R₀.proj_band_mem_image _ _)))).symm) (P ∘ ι₀.symm)
  rw [show (P ∘ ι₀.symm) ∘ ek.symm.trans ι₀ = P ∘ ek.symm from
    funext fun k => congrArg P (ι₀.symm_apply_apply _)] at h'
  -- the framings of the two sides differ by positive factors
  let c : Fin T.numComponents → ℝ := fun d => Sum.elim (fun _ => δ₂⁻¹) (fun _ => δ⁻¹) (e.symm d)
  have hc : ∀ d, 0 < c d := fun d => by
    rcases hx : e.symm d with i | j <;> simp [c, hx, hδ, hδ₂]
  let w : Fin T.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun d t => c d • T.framing d t
  have hw : ∀ d, IsFraming (T.curve d) (w d) := fun d =>
    (T.isFraming d).smul_pos (c := fun _ => c d) contDiff_const (fun _ => rfl) fun _ => hc d
  let T₁ : SpatialFramedLink := ⟨T.toLink, w, hw⟩
  have hnum : ∀ d, T₁.framingNumber d = T.framingNumber d := fun d =>
    framingNumber_eq_of_hasPushOffLinking _ _
        ((T.hasPushOffLinking_framingNumber d).smul_pos (hc d))
  have hTF : ∀ i t, T₁.toFramedLink.band (e (.inl i)) t = F.toFramedLink.band i t := fun i t => by
    have hcurve : T.curve (e (.inl i)) t = F.curve i t := by
      rw [← hτT.1.core, hinl, squeeze_zero, hτ.1.core]
    refine Bundle.TotalSpace.ext hcurve (heq_of_eq ?_)
    show c (e (.inl i)) • T.framing (e (.inl i)) t = F.framing i t
    rw [show c (e (.inl i)) = δ₂⁻¹ by simp [c], hT, hF,
      show Link.tubeVector τT (e (.inl i)) t =
        Link.tubeVector (fun k q => τ k (q.1, squeeze δ₂ q.2)) i t by
          simp only [Link.tubeVector, funext (hinl i)],
      hτ.1.tubeVector_shrink (δ := fun _ => δ₂) fun _ => hδ₂, smul_smul, inv_mul_cancel₀ hδ₂.ne',
      one_smul]
  let Cs : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    { numComponents := n
      band := fun j => T₁.toFramedLink.band (e (.inr j))
      isFramedLinkBand := ⟨fun _ => T₁.toFramedLink.isFramedLinkBand.smooth _,
        fun _ => T₁.toFramedLink.isFramedLinkBand.periodic _,
        fun i j s t h => (T₁.toFramedLink.isFramedLinkBand.injective _ _ s t h).imp
          (fun h => Sum.inr_injective (e.injective h)) id,
        fun _ => T₁.toFramedLink.isFramedLinkBand.independent _⟩ }
  have hCsT : ∀ j t, (Cs.band j t).proj ∈ T.toLink.image := fun j t =>
    mem_iUnion.2 ⟨_, t, rfl⟩
  have hCsF : ∀ j t, (Cs.band j t).proj ∉ F.toLink.image := fun j t hm => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    have h : T.curve (e (.inl i)) s = T.curve (e (.inr j)) t :=
      (congrArg Bundle.TotalSpace.proj (hTF i s)).trans hs
    exact Sum.inl_ne_inr (e.injective (T.eq_imp _ _ _ _ h).1)
  have hdC : Disjoint R₀.image Cs.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, s, hs⟩ := FramedLink.mem_image.1 hx'
    exact hR₀T k t (hs ▸ hCsT j s)
  have hdF : Disjoint (R₀.union Cs hdC).image F.toFramedLink.image :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
      have hx := F.image_toFramedLink ▸ hx'
      revert hx
      show (Fin.append R₀.band Cs.band k t).proj ∈ F.toLink.image → False
      refine Fin.addCases (fun k => ?_) (fun j => ?_) k
      · rw [Fin.append_left]
        exact hR₀.notMem_of_mem_left (R₀.proj_band_mem_image _ _)
      · rw [Fin.append_right]
        exact hCsF j t
  -- the cores are carried by the gluing
  have hcore : ∀ j t, C.band (ec j) t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (Cs.band j t) := fun j t => by
    let q : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) := ⟨(t, 0), ((0 : ℝ), ((δ⁻¹ : ℝ) : ℂ))⟩
    have hτd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τT (e (.inr j))) (t, 0) :=
      ((hτT.1.smooth _).differentiable (by simp) _).mdifferentiableAt
    have hsmul : ((0 : ℝ), ((δ⁻¹ : ℝ) : ℂ)) = δ⁻¹ • ((0 : ℝ), (1 : ℂ)) := by
      simp [Prod.smul_mk, Complex.real_smul]
    have hsq : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
        (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) :=
      (isLocalDiffeomorphAt_squeeze hδ _).mdifferentiableAt (by simp)
    have h1 : tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) q =
        ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
      refine Bundle.TotalSpace.ext (by simp [q, tangentMap, squeeze_zero]) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) _ (t, 0) ((0 : ℝ), ((δ⁻¹ : ℝ) : ℂ)) = _
      rw [mfderiv_eq_fderiv]
      have hlin : fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0)
          ((0 : ℝ), ((δ⁻¹ : ℝ) : ℂ)) = ((0 : ℝ), (1 : ℂ)) := by
        rw [hsmul, map_smul, fderiv_squeeze_core hδ t]
        simp [Prod.smul_mk, Complex.real_smul, hδ.ne']
      exact hlin
    have h2 : tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τT (e (.inr j))) q = Cs.band j t := by
      refine Bundle.TotalSpace.ext (hτT.1.core _ t) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) _ (t, 0)
        ((0 : ℝ), ((δ⁻¹ : ℝ) : ℂ)) = c (e (.inr j)) • T.framing (e (.inr j)) t
      rw [mfderiv_eq_fderiv, show c (e (.inr j)) = δ⁻¹ by simp [c], hT]
      exact (congrArg (fderiv ℝ (τT (e (.inr j))) (t, 0)) hsmul).trans
        ((fderiv ℝ _ _).map_smul _ _)
    have hp0 : (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) = (t, 0) := by simp [squeeze_zero]
    rw [hC, ← h1, ← h2, ← tangentMap_comp_at _ ((H.source_tubes.isLocalDiffeomorph j
        _).mdifferentiableAt (by simp)) hsq,
      ← tangentMap_comp_at _ (by
        show MDifferentiableAt _ _ _ (τT (e (.inr j)) (t, 0))
        rw [hτT.1.core]
        exact hψd _ (hCsF j t)) hτd,
      show θ j ∘ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) =
        (ψ ∘ toSphereThree) ∘ τT (e (.inr j)) from funext fun q => (hinr j q).symm]
  let ι : Fin (K.numComponents + C.numComponents) ≃ Fin (R₀.numComponents + n) :=
    finSumFinEquiv.symm.trans ((ι₀.sumCongr ec.symm).trans finSumFinEquiv)
  let Q : Fin (R₀.numComponents + n) → ℂ[X] :=
    Fin.append (P ∘ ι₀.symm) fun _ => levelKirbyColour a p
  have hL : ∀ (k : Fin (K.numComponents + C.numComponents)) t, (K.union C hd).band k t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ((R₀.union Cs hdC).band (ι k) t) := fun k t => by
    show Fin.append K.band C.band k t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (Fin.append R₀.band Cs.band (ι k) t)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.append_left, show ι (Fin.castAdd _ i) = Fin.castAdd _ (ι₀ i) by simp [ι],
        Fin.append_left, hι₀]
    · obtain ⟨j, rfl⟩ := ec.surjective j
      rw [Fin.append_right, show ι (Fin.natAdd _ (ec j)) = Fin.natAdd _ j by simp [ι],
        Fin.append_right, hcore]
  have h := hΦ.apply_threadEach_of_band_eq g (R₀.union Cs hdC) hdF (K.union C hd) ι hL Q
  have hQ : (Fin.append P (fun _ => levelKirbyColour a p) :
      Fin (K.numComponents + C.numComponents) → ℂ[X]) = Q ∘ ι := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [ι, Q]
  replace h := (congrArg (fun P => Φ (SkeinModule.threadEach M.orientation a (K.union C hd) P))
    hQ).trans h
  -- one bracket
  have hd₁ : Disjoint R₀.image T₁.toFramedLink.image := by
    rwa [T₁.image_toFramedLink, ← T.image_toFramedLink]
  let π : Fin (R₀.numComponents + n + F.numComponents) ≃
      Fin (R₀.numComponents + T.numComponents) :=
    finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        (((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans e)).trans finSumFinEquiv)))
  have hπ : ∀ (k : Fin (R₀.numComponents + n + F.numComponents)) t,
      (R₀.union T₁.toFramedLink hd₁).band (π k) t =
      ((R₀.union Cs hdC).union F.toFramedLink hdF).band k t := fun k t => by
    let bT : Fin T.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      T₁.toFramedLink.band
    let bC : Fin n → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := Cs.band
    let bF : Fin F.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      F.toFramedLink.band
    show Fin.append R₀.band bT (π k) t = Fin.append (Fin.append R₀.band bC) bF k t
    refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left, Fin.append_left,
          show π (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ i by simp [π], Fin.append_left]
      · rw [Fin.append_left, Fin.append_right,
          show π (Fin.castAdd _ (Fin.natAdd _ j)) = Fin.natAdd _ (e (.inr j)) by simp [π],
          Fin.append_right]
    · rw [Fin.append_right,
        show π (Fin.natAdd _ i) = Fin.natAdd _ (e (.inl i)) by simp [π], Fin.append_right]
      exact hTF i t
  have hb : SkeinModule.threadEach (standardOrientation 3) a
      ((R₀.union Cs hdC).union F.toFramedLink hdF) (Fin.append Q fun _ => levelKirbyColour a p) =
      SkeinModule.threadEach (standardOrientation 3) a (R₀.union T.toFramedLink hR₀')
        (Fin.append (P ∘ ι₀.symm) fun _ => levelKirbyColour a p) := by
    refine (SkeinModule.threadEach_of_band_eq (K := (R₀.union Cs hdC).union F.toFramedLink hdF)
      (K' := R₀.union T₁.toFramedLink hd₁) π (fun _ => false) hπ _).symm.trans ?_
    refine (congrArg (SkeinModule.threadEach _ a _) (funext fun k => ?_)).trans
      (threadEach_union_eq_of_framingNumber_eq hw T.isFraming hnum R₀ hd₁ hR₀' (A := a) _ _)
    obtain ⟨k, rfl⟩ := π.surjective k
    let Ω : Fin F.numComponents → ℂ[X] := fun _ => levelKirbyColour a p
    show Fin.append Q Ω (π.symm (π k)) =
      Fin.append (P ∘ ι₀.symm)
        (fun _ : Fin T.numComponents => levelKirbyColour a p) (π k)
    rw [π.symm_apply_apply]
    refine Fin.addCases (fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k) (fun i => ?_) k <;>
      simp [π, Q, Ω]
  have hcard : T.numComponents = F.numComponents + n := by
    simpa using (Fintype.card_congr e).symm
  refine h'.trans ?_
  rw [h, hb]
  exact normalisation_add (LinkDiagram.bhmvKappa_ne_zero ha hp) hcard _ _

/-- The functional of a surgery on a link off the tubes is, up to powers of `η` and `κ`, that of
the manifold on the link beside the cores threaded with the Kirby colour. -/
theorem apply_surgery (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (H : IsSurgeryExchange M.orientation N.orientation θ ρ φ)
    (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents) (hδ : 0 < δ) (hδ₂ : 0 < δ₂)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hF : ∀ i t, F.framing i t = Link.tubeVector τ i t)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hT : ∀ c t, T.framing c t = Link.tubeVector τT c t)
    (gT : T.toLink.IsSurgeryGluing N.orientation τT (φ ∘ ψ) σT)
    (hinl : ∀ i q, τT (e (.inl i)) q = τ i (q.1, squeeze δ₂ q.2))
    (hinr : ∀ j q, ψ (toSphereThree (τT (e (.inr j)) q)) = θ j (q.1, squeeze δ q.2))
    (hout : ∀ q ∉ T.toLink.sphereImage, q ∉ F.toLink.sphereImage ∧ ψ q ∉ tubeCores θ)
    (hΦ : F.IsPresentationFunctional ψ p Φ) (hΦ' : T.IsPresentationFunctional (φ ∘ ψ) p Φ')
    (K : FramedLink (𝓡 3) M.carrier)
    (hK : ∀ i t, ∃ x ∉ T.toLink.image, ψ (toSphereThree x) = (K.band i t).proj)
    (C : FramedLink (𝓡 3) M.carrier) (ec : Fin n ≃ Fin C.numComponents)
    (hC : ∀ j t, C.band (ec j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hd : Disjoint K.image C.image)
    (K' : FramedLink (𝓡 3) N.carrier) (ek : Fin K.numComponents ≃ Fin K'.numComponents)
    (hK' : ∀ i t, K'.band (ek i) t = tangentMap (𝓡 3) (𝓡 3) φ (K.band i t)) :
    Φ' (SkeinModule.mk N.orientation ℂ a K') =
      LinkDiagram.so3Eta p a ^ n * LinkDiagram.bhmvKappa p a ^
          (IntegralForm.signature F.linkingMatrix - IntegralForm.signature T.linkingMatrix) *
        Φ (SkeinModule.threadEach M.orientation a (K.union C hd)
          (Fin.append (fun _ => X) fun _ => levelKirbyColour a p)) := by
  have h := hΦ.apply_surgery_threadEach hp ha H e hδ hδ₂ hτ hF g hτT hT gT hinl hinr hout hΦ' K
    hK C ec hC hd K' ek hK' fun _ => X
  rwa [show (fun _ : Fin K.numComponents => (X : ℂ[X])) ∘ ek.symm = fun _ => X from rfl,
    SkeinModule.threadEach_X] at h

end SpatialFramedLink.IsPresentationFunctional

end Canon

end
