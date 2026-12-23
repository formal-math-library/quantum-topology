import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegSpread
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegWindow

/-!
# Resolving a link of the handlebody in a window

A link of the standard handlebody whose points outside the square of a window lie flat in the
middle level is, in the skein module, a combination of flat links of the middle level with the
same points outside the square: its crossings are resolved inside the square, and the links so
obtained are framed upright.

## Main results

* `Canon.BHMVPlanar.exists_upright_of_section`
* `Canon.BHMVPlanar.mk_mem_span_upright`
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)
open Skein.BoxAlgebra (square)

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ}

@[simp] lemma coe_middleSection (b : planarRegion g) :
    (middleSection g b : Space) = !₂[b.1.1, b.1.2, 1 / 2] := by
  ext k
  fin_cases k <;> simp [middleSection, thickenedRegionMap, Skein.PlaneSpin.domainSpaceMap,
    Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap, middleHeight]

/-- A link in the middle level with immersed shadow is a framing multiple of the flat link with
its points. -/
theorem exists_upright_of_section (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hsec : ∀ i t, L.curve i t = middleSection g (regionProj g (L.curve i t)))
    (himm : ∀ i t, L.shadowVelocity 𝓘(ℝ, ℝ × ℝ) (regionProj g) i t ≠ 0) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace L').support = framed (𝓡 3) (slabMap id) '' planarLift (planePoints L) ∧
      Skein.IsFramingMultiple (standardHandlebodyOrientation [g]) R A
        (SkeinModule.mk _ R A L) (SkeinModule.mk _ R A L') := by
  set x : Fin L.numComponents → ℝ → Space := fun i t => (L.curve i t).1
  have hx : ∀ i, ContDiff ℝ ∞ (x i) := fun i =>
    (contMDiff_subtype_val.comp (L.contMDiff_curve i)).contDiff
  have hx2 : ∀ i t, x i t 2 = 1 / 2 := fun i t => by
    simp only [x]
    rw [hsec i t]
    simp
  have hv : ∀ i t, deriv (x i) t 0 ≠ 0 ∨ deriv (x i) t 1 ≠ 0 := fun i t => by
    by_contra h
    push Not at h
    refine himm i t ((Skein.shadowVelocity_eq_differential
      (isLineFibred_regionProj g).contMDiff i t).trans
        (differential_regionProj_eq_zero (z := ⟨L.curve i t, curveVelocity (𝓡 3) (L.curve i) t⟩)
          ?_ h.1 h.2))
    show mfderiv (𝓡 3) (𝓡 3) Subtype.val (L.curve i t) (curveVelocity (𝓡 3) (L.curve i) t) =
      deriv (x i) t
    rw [← curveVelocity_eq_deriv]
    exact (DFunLike.congr_fun (mfderiv_comp t
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((L.contMDiff_curve i).mdifferentiableAt (by simp))) (1 : ℝ)).symm
  let K : FramedLink (𝓡 3) Space :=
    { numComponents := L.numComponents
      band := fun i t => ⟨x i t, !₂[0, 0, 2]⟩
      isFramedLinkBand :=
        ⟨fun i => (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
          ((hx i).prodMk contDiff_const).contMDiff,
        fun i t => congrArg (fun q : Space => (⟨q, !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space))
          (congrArg Subtype.val (L.periodic_curve i t)),
        fun i j s t e => L.isFramedLinkBand.injective i j s t (Subtype.ext e),
        fun i t => by
          have e : (curveVelocity (𝓡 3) (x i) t : Space) = deriv (x i) t :=
            curveVelocity_eq_deriv (x i) t
          show LinearIndependent ℝ (M := Space)
            ![(curveVelocity (𝓡 3) (x i) t : Space), !₂[0, 0, 2]]
          rw [e]
          refine LinearIndependent.pair_iff.2 fun a b hab => ?_
          have h0 := congrArg (fun v : Space => v 0) hab
          have h1 := congrArg (fun v : Space => v 1) hab
          have h2 := congrArg (fun v : Space => v 2) hab
          simp at h0 h1 h2
          rcases hv i t with h | h
          · obtain rfl := h0.resolve_right h
            exact ⟨rfl, by simpa using h2⟩
          · obtain rfl := h1.resolve_right h
            exact ⟨rfl, by simpa using h2⟩⟩ }
  obtain ⟨L', hL'⟩ := exists_inSpace_eq (genera := [g]) (K := K) (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact (L.curve i t).2)
  obtain ⟨e, he⟩ : ∃ e : Fin K.numComponents ≃ Fin L'.numComponents,
      ∀ i t, (L'.curve (e i) t : Space) = K.curve i t := by
    have : ∀ K', inSpace L' = K' → ∃ e : Fin K'.numComponents ≃ Fin L'.numComponents,
        ∀ i t, (L'.curve (e i) t : Space) = K'.curve i t := by
      rintro _ rfl
      exact ⟨Equiv.refl _, fun _ _ => rfl⟩
    exact this K hL'
  refine ⟨L', ?_, Skein.mk_isFramingMultiple_of_curve_eq _ R finrank_euclideanSpace_fin L L' e
    fun i t => Subtype.ext (he i t)⟩
  rw [hL', framed_slabMap_id_image]
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    refine ⟨(x i t 0, x i t 1), ⟨x i t, ?_, rfl⟩, TotalSpace.ext ?_ HEq.rfl⟩
    · rw [inSpace, FramedLink.image_map]
      exact mem_image_of_mem _ (FramedLink.mem_image_iff.2 ⟨i, t, rfl⟩)
    · ext k
      fin_cases k <;> simp [K, hx2]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [inSpace, FramedLink.image_map] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy
    refine mem_iUnion.2 ⟨i, t, TotalSpace.ext ?_ HEq.rfl⟩
    ext k
    fin_cases k
    exacts [rfl, rfl, hx2 i t]

variable {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hinj : Injective G)
  (hdet : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
    (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2)
  (hreg : ∀ z, G z ∈ planarRegion g)
include hG hinj hdet hreg

/-- **Resolution in a window.** A link which near its points outside the square of a window lies
flat is a combination of flat links with the same points outside the square. -/
theorem mk_mem_span_upright (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hout : ∀ q ∈ planePoints L, q ∉ G '' square → q ∈ O)
    (hflat : ∀ z ∈ (inSpace L).support, (z.proj 0, z.proj 1) ∈ O →
      z = (⟨!₂[z.proj 0, z.proj 1, 1 / 2], !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space)) :
    SkeinModule.mk (standardHandlebodyOrientation [g]) R A L ∈ Submodule.span R
      {v | ∃ (L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (P : Set (ℝ × ℝ)),
        (inSpace L₁).support = framed (𝓡 3) (slabMap id) '' planarLift P ∧
        P \ G '' square = planePoints L \ G '' square ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) R A L₁ = v} := by
  have hE : finrank ℝ (ℝ × ℝ) = 2 := by simp
  set W := slabWindow hG hinj hdet hreg
  have hWb : ∀ z, (W.base z : ℝ × ℝ) = G z := fun _ => rfl
  have hsq : IsOpen square := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  set U : Set (planarRegion g) := W.base '' square
  have hUo : IsOpen U := (W.isSurfaceWindow.isOpenEmbedding hE).isOpenMap _ hsq
  set p := regionProj g
  have hU : ∀ y, p y ∈ U ↔ ((y : Space) 0, (y : Space) 1) ∈ G '' square := fun y =>
    ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, (hWb z).symm.trans (congrArg Subtype.val e)⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, Subtype.ext ((hWb z).trans e)⟩⟩
  have hpt : ∀ y ∈ L.image, ((y : Space) 0, (y : Space) 1) ∈ planePoints L := fun y hy => by
    refine ⟨y.1, ?_, rfl⟩
    rw [inSpace, FramedLink.image_map]
    exact mem_image_of_mem _ hy
  set K := {a ∈ L.support | p a.proj ∉ U}
  have hK : ∀ a ∈ K, ((a.proj : Space) 2 = 1 / 2) ∧
      differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) p a.proj a.2 = 0 := by
    rintro a ⟨ha, hpU⟩
    have hs : tangentMap (𝓡 3) (𝓡 3) Subtype.val a ∈ (inSpace L).support := by
      rw [inSpace, FramedLink.support_map]
      exact mem_image_of_mem _ ha
    have e := hflat _ hs (hout _ (hpt _ (mem_image_of_mem _ ha)) fun h => hpU ((hU _).2 h))
    refine ⟨?_, differential_regionProj_eq_zero (z := a) (v := !₂[0, 0, 2]) ?_ (by simp)
      (by simp)⟩
    · have := congrArg (fun w : TangentBundle (𝓡 3) Space => w.proj 2) e
      simpa [tangentMap] using this
    · exact eq_of_heq (TotalSpace.mk.inj e).2
  have hinjK : InjOn p (TotalSpace.proj '' K) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    have e' := congrArg Subtype.val e
    simp only [p, coe_regionProj, Prod.mk.injEq] at e'
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    exacts [e'.1, e'.2, (hK a ha).1.trans (hK b hb).1.symm]
  have himm : ∀ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L'.IsPinned p U K →
      ∀ i t, p (L'.curve i t) ∉ U → L'.shadowVelocity 𝓘(ℝ, ℝ × ℝ) p i t ≠ 0 := by
    intro L' hL' i t hn hv
    have hp := isLineFibred_regionProj g
    have hli := L'.isFramedLinkBand.independent i t
    obtain ⟨k, hk⟩ := hp.exists_smul_eq (hli.ne_zero (1 : Fin 2))
      (hK (L'.band i t) (hL'.subset ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hn⟩)).2
      ((Skein.shadowVelocity_eq_differential hp.contMDiff i t).symm.trans hv)
    exact one_ne_zero (LinearIndependent.pair_iff.1 hli 1 (-k)
      (by rw [one_smul, neg_smul]; exact (add_neg_eq_zero).2 hk.symm)).1
  have hflatO : L.IsFlatOutside p (middleSection g) U := fun y hy hyU => by
    have hc : Continuous fun w : standardHandlebodyUnion [g] => ((w : Space) 0, (w : Space) 1) :=
      (((PiLp.continuous_apply 2 _ 0)).prodMk (PiLp.continuous_apply 2 _ 1)).comp
        continuous_subtype_val
    filter_upwards [(hO.preimage hc).mem_nhds (hout _ (hpt y hy) fun h => hyU ((hU _).2 h))]
      with w hwO hw
    obtain ⟨a, ha, rfl⟩ := hw
    have hs : tangentMap (𝓡 3) (𝓡 3) Subtype.val a ∈ (inSpace L).support := by
      rw [inSpace, FramedLink.support_map]
      exact mem_image_of_mem _ ha
    have e := congrArg (fun w : TangentBundle (𝓡 3) Space => w.proj) (hflat _ hs hwO)
    refine Subtype.ext ?_
    refine e.trans ?_
    ext k
    fin_cases k <;> simp [tangentMap, p]
  have hinv : FramedLink.IsPinnedSkeinInvariant (standardHandlebodyOrientation [g]) p U K A
      fun L' => SkeinModule.mk (standardHandlebodyOrientation [g]) R A L' :=
    ⟨fun _ _ _ h => SkeinModule.mk_eq_mk_of_isIsotopic h.isIsotopic,
      fun φ K' _ _ _ hφ _ h hA hB _ => SkeinModule.mk_kauffmanTriple ⟨φ, K', hφ, h, hA, hB⟩,
      fun φ _ _ hφ _ h _ => SkeinModule.mk_trivialCircleExtension ⟨φ, hφ, h⟩⟩
  refine Submodule.span_le.2 ?_ (hinv.mem_span hE (isIntervalBundleWithZeroSection_regionProj g)
    (fun _ => BoundarylessManifold.isInteriorPoint) hUo hinjK himm rfl hflatO)
  rintro _ ⟨L₀, ⟨hpin, -, hr, -, hsec, -⟩, rfl⟩
  obtain ⟨L₁, hL₁, k, hk⟩ := exists_upright_of_section (R := R) (A := A) L₀ hsec hr.immersed
  rw [SetLike.mem_coe, hk]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨L₁, planePoints L₀, hL₁, ?_, rfl⟩)
  have key : ∀ {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}, L'.IsPinned p U K →
      planePoints L' \ G '' square =
        (fun y : standardHandlebodyUnion [g] => ((y : Space) 0, (y : Space) 1)) ''
          (TotalSpace.proj '' K) := fun {L'} hL' => by
    ext q
    constructor
    · rintro ⟨⟨_, hy, rfl⟩, hn⟩
      rw [inSpace, FramedLink.image_map] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨y, hL'.mem_image hy fun h => hn ((hU _).1 h), rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨⟨a.proj.1, ?_, rfl⟩, fun h => ha.2 ((hU _).2 h)⟩
      rw [inSpace, FramedLink.image_map]
      exact mem_image_of_mem _ (mem_image_of_mem _ (hL'.superset ha).1)
  exact (key hpin).trans (key rfl).symm

end Canon.BHMVPlanar

end
