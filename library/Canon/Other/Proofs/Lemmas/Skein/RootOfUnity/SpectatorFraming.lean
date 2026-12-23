import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorMap
import Canon.Other.Proofs.Lemmas.Skein.Slide.FramingChange

/-!
# Spectators with combinations of colours see framing numbers

The skein beside a coloured link does not see the directions of its components, and in space the
bracket of a link threaded with combinations of colours sees the framings of its components only
through the framing numbers.

## Main results

* `Canon.Skein.spectatorMap_eq_of_band_eq`
* `Canon.Skein.spectatorMap_map`
* `Canon.Skein.SpaceBracket.threadValue_map`
* `Canon.Skein.SpaceBracket.threadValue_eq_of_framingNumber`
* `Canon.Skein.spaceBracket_spectatorMap_eq_of_framingNumber`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

/-- The framing number of a component depends on that component alone. -/
lemma framingNumber_eq_of_curve_eq {F F' : SpatialFramedLink} {i : Fin F.numComponents}
    {j : Fin F'.numComponents} (hc : ∀ t, F.curve i t = F'.curve j t)
    (hf : ∀ t, F.framing i t = F'.framing j t) : F.framingNumber i = F'.framingNumber j := by
  have e : F.pushOff i = F'.pushOff j := funext₂ fun ε t => by simp [pushOff, hc, hf]
  simp only [framingNumber, e, funext hc]

end SpatialFramedLink

namespace Skein

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
  {U : TopologicalSpace.Opens M} {K : FramedLink I M}

/-- Beside an open set the directions of the components of a coloured link do not matter. -/
theorem spectatorMap_eq_of_band_eq {b : Fin K.numComponents → ℝ → TangentBundle I M}
    {hb : IsFramedLinkBand b} (r : Fin K.numComponents → Bool)
    (h : ∀ c t, b c (if r c then -t else t) = K.band c t)
    (hU : Disjoint (U : Set M) K.image)
    (hU' : Disjoint (U : Set M) (⟨_, b, hb⟩ : FramedLink I M).image)
    (P : Fin K.numComponents → R[X]) :
    spectatorMap (K := ⟨_, b, hb⟩) o A hU' P = spectatorMap o A hU P := by
  refine SkeinModule.hom_ext fun L => ?_
  rw [spectatorMap_mk, spectatorMap_mk, spectatorSkein, spectatorSkein]
  set L' := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv
  exact SkeinModule.threadEach_of_band_eq (o := o) (A := A)
    (K := L'.union K (disjoint_image_val hU L))
    (K' := L'.union ⟨_, b, hb⟩ (disjoint_image_val hU' L))
    (Equiv.refl _) (Fin.append (fun _ => false) r)
    (fun c t => Fin.addCases
      (fun i => by
        show Fin.append L'.band b (Fin.castAdd _ i)
          (if Fin.append (fun _ => false) r (Fin.castAdd _ i) then -t else t) =
            Fin.append L'.band K.band (Fin.castAdd _ i) t
        simp)
      (fun i => by
        show Fin.append L'.band b (Fin.natAdd _ i)
          (if Fin.append (fun _ => false) r (Fin.natAdd _ i) then -t else t) =
            Fin.append L'.band K.band (Fin.natAdd _ i) t
        simp [h]) c)
    (Fin.append (fun _ => X) P)

/-- The skein beside a coloured link commutes with inclusions of open sets missing the link. -/
theorem spectatorMap_map {W : TopologicalSpace.Opens M} {k : U → W}
    (hkv : ∀ x, (k x : M) = x) (hks : ContMDiff I I ∞ k) (hki : Injective k)
    (hko : IsOrientationPreserving (o.restrict U) (o.restrict W) k)
    (hU : Disjoint (U : Set M) K.image) (hW : Disjoint (W : Set M) K.image)
    (P : Fin K.numComponents → R[X]) (x : SkeinModule (o.restrict U) R A) :
    spectatorMap o A hW P (SkeinModule.map R A hks hki hko x) = spectatorMap o A hU P x := by
  refine LinearMap.congr_fun (f := (spectatorMap o A hW P).comp (SkeinModule.map R A hks hki hko))
    (SkeinModule.hom_ext fun L => ?_) x
  rw [LinearMap.comp_apply, SkeinModule.map_mk, spectatorMap_mk, spectatorMap_mk, spectatorSkein,
    spectatorSkein]
  set L' := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv
  set L'' := (L.map hks hki hko.injective_mfderiv).map (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective (o.isOrientationPreserving_restrict W).injective_mfderiv
  have hb : ∀ (i : Fin L.numComponents) t, L''.band i t = L'.band i t := fun i t =>
    (tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hks.mdifferentiableAt (by simp))).symm.trans
      (congrArg (fun f : U → M => tangentMap I I f (L.band i t)) (funext hkv))
  exact SkeinModule.threadEach_of_band_eq (o := o) (A := A)
    (K := L'.union K (disjoint_image_val hU L))
    (K' := L''.union K (disjoint_image_val hW (L.map hks hki hko.injective_mfderiv)))
    (Equiv.refl _) (fun _ => false)
    (fun c t => Fin.addCases
      (fun i => by
        show Fin.append L''.band K.band (Fin.castAdd _ i) t =
          Fin.append L'.band K.band (Fin.castAdd _ i) t
        exact (congrFun (Fin.append_left L''.band K.band i) t).trans
          ((hb i t).trans (congrFun (Fin.append_left L'.band K.band i) t).symm))
      (fun i => by
        show Fin.append L''.band K.band (Fin.natAdd _ i) t =
          Fin.append L'.band K.band (Fin.natAdd _ i) t
        exact (congrFun (Fin.append_right L''.band K.band i) t).trans
          (congrFun (Fin.append_right L'.band K.band i) t).symm) c)
    (Fin.append (fun _ => X) P)

end

namespace SpaceBracket

open FrameParity WritheForm LaurentPolynomial

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threaded brackets commute with ring maps. -/
theorem threadValue_map {S : Type*} [CommRing S] (f : R →+* S) (L : FramedLink (𝓡 3) E3)
    (P : Fin L.numComponents → R[X]) :
    threadValue (Units.map (f : R →* S) A) L (fun c => (P c).map f) = f (threadValue A L P) := by
  rw [threadValue_eq_sum_of_subset _ L _ (s := fun c => (P c).support)
    fun c => Polynomial.support_map_subset _ _]
  simp [threadValue, linkValue_map]

/-- The framing number of a component of a framed link in space depends on its band alone. -/
lemma framingNumber_toSpatial_eq_of_band_eq {F G : FramedLink (𝓡 3) E3}
    {i : Fin F.numComponents} {j : Fin G.numComponents} (h : F.band i = G.band j) :
    (toSpatial F).framingNumber i = (toSpatial G).framingNumber j :=
  SpatialFramedLink.framingNumber_eq_of_curve_eq
    (fun t => congrArg Bundle.TotalSpace.proj (congrFun h t))
    (fun t => congrArg (fun z : TangentBundle (𝓡 3) E3 => (z.2 : E3)) (congrFun h t))

/-- Threaded with combinations of colours, a link in space sees the framings of its components
only through the framing numbers. -/
theorem threadValue_eq_of_framingNumber {L : FramedLink (𝓡 3) E3}
    {b : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) E3} {hb : IsFramedLinkBand b}
    (hc : ∀ i t, (b i t).proj = L.curve i t)
    (h : ∀ i : Fin L.numComponents,
      (toSpatial ⟨_, b, hb⟩).framingNumber i = (toSpatial L).framingNumber i)
    {ι : Type*} [Fintype ι] (w : Fin L.numComponents → ι → R)
    (m : Fin L.numComponents → ι → ℤ) :
    threadValue A (⟨_, b, hb⟩ : FramedLink (𝓡 3) E3)
        (fun i : Fin L.numComponents => ∑ a, w i a • Chebyshev.S R (m i a)) =
      threadValue A L fun i => ∑ a, w i a • Chebyshev.S R (m i a) := by
  obtain ⟨n, b₀, hb₀⟩ := L
  obtain ⟨g, rfl⟩ : ∃ g : Fin n → ℝ → E3, b = fun i t => ⟨(b₀ i t).proj, g i t⟩ :=
    ⟨fun i t => (b i t).2, funext₂ fun i t => Bundle.TotalSpace.ext (hc i t) HEq.rfl⟩
  rw [threadValue_sum, threadValue_sum]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  let f : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A
  have hA : Units.map (f : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A :=
    Units.ext (by simp [f])
  have hd := congrArg f (threadValue_colour_of_framing (toSpatial ⟨n, b₀, hb₀⟩).toLink
    (toSpatial ⟨n, b₀, hb₀⟩).isFraming (g := g) (toSpatial ⟨n, _, hb⟩).isFraming
    fun i => m i (c i))
  have e : ∀ (L : FramedLink (𝓡 3) E3) (k : Fin L.numComponents → ℤ),
      threadValue A L (fun j => Chebyshev.S R (k j)) =
        f (threadValue (isUnit_T (R := ℤ) 1).unit L fun j => Chebyshev.S ℤ[T;T⁻¹] (k j)) :=
    fun L k => by rw [← threadValue_map, hA]; simp [Polynomial.Chebyshev.map_S]
  rw [Finset.prod_eq_one fun j _ => ?_, one_mul] at hd
  · exact (e ⟨n, _, hb⟩ fun j : Fin n => m j (c j)).trans
      (hd.trans (e ⟨n, b₀, hb₀⟩ fun j : Fin n => m j (c j)).symm)
  · rw [show (⟨(toSpatial ⟨n, b₀, hb₀⟩).toLink, g, (toSpatial ⟨n, _, hb⟩).isFraming⟩ :
      SpatialFramedLink).framingNumber j = (toSpatial ⟨n, b₀, hb₀⟩).framingNumber j from h j]
    simp

end SpaceBracket

open SpaceBracket WritheForm

/-- In space the bracket beside a link coloured with combinations of colours sees its framings
only through the framing numbers. -/
theorem spaceBracket_spectatorMap_eq_of_framingNumber {R : Type*} [CommRing R] [Nontrivial R]
    {A : Rˣ}
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {hb : IsFramedLinkBand b} (hc : ∀ i t, (b i t).proj = K.curve i t)
    (h : ∀ i : Fin K.numComponents,
      (toSpatial ⟨_, b, hb⟩).framingNumber i = (toSpatial K).framingNumber i)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) K.image)
    (hU' : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3)))
      (⟨_, b, hb⟩ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).image)
    {ι : Type*} [Fintype ι] (w : Fin K.numComponents → ι → R)
    (m : Fin K.numComponents → ι → ℤ) :
    spaceBracket A ∘ₗ spectatorMap (K := ⟨_, b, hb⟩) (standardOrientation 3) A hU'
        (fun i : Fin K.numComponents => ∑ a, w i a • Chebyshev.S R (m i a)) =
      spaceBracket A ∘ₗ spectatorMap (standardOrientation 3) A hU
        fun i => ∑ a, w i a • Chebyshev.S R (m i a) := by
  classical
  refine SkeinModule.hom_ext fun L => ?_
  simp only [LinearMap.comp_apply, spectatorMap_mk, spectatorSkein]
  set L' := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv
  let w' : Fin (L'.numComponents + K.numComponents) → Option ι → R :=
    Fin.append (fun _ a => if a = none then 1 else 0) fun i a => a.elim 0 (w i)
  let m' : Fin (L'.numComponents + K.numComponents) → Option ι → ℤ :=
    Fin.append (fun _ _ => 1) fun i a => a.elim 0 (m i)
  have hP : (Fin.append (fun _ => X) fun i : Fin K.numComponents =>
      ∑ a, w i a • Chebyshev.S R (m i a) : Fin (L'.numComponents + K.numComponents) → R[X]) =
      fun i => ∑ a, w' i a • Chebyshev.S R (m' i a) := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [w', m', Fintype.sum_option]
  refine (spaceBracket_threadEach A _ _).trans (Eq.trans ?_ (spaceBracket_threadEach A _ _).symm)
  refine (congrArg (threadValue A _) hP).trans ((threadValue_eq_of_framingNumber A
    (L := L'.union K (disjoint_image_val hU L)) (hb := (L'.union ⟨_, b, hb⟩
      (disjoint_image_val hU' L)).isFramedLinkBand) (fun i t => ?_) (fun i => ?_) w' m').trans
    (congrArg (threadValue A _) hP).symm)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [FramedLink.union, FramedLink.curve, hc]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact framingNumber_toSpatial_eq_of_band_eq
        ((Fin.append_left L'.band b i).trans (Fin.append_left L'.band K.band i).symm)
    · exact ((framingNumber_toSpatial_eq_of_band_eq (G := ⟨_, b, hb⟩) (j := i)
          (Fin.append_right L'.band b i)).trans (h i)).trans
        (framingNumber_toSpatial_eq_of_band_eq (G := K) (j := i)
          (Fin.append_right L'.band K.band i)).symm

end Skein

end Canon

end
