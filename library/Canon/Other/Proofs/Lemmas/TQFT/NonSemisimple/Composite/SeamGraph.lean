import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Meeting
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarStretch
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# The graph of two cobordisms glued along a seam

Two decorated cobordisms whose strands end along the vertical lines of their collars of a common
surface are laid into a manifold in which the two collars make up one smooth seam. Their graphs
then make up one ribbon graph of the manifold: a chain of arcs through the middle points becomes
an arc or a circle, and the free ends that are left are the points of the two outer surfaces.

## Main definitions

* `Canon.DecoratedSurface.EndsAlongLines`: arcs end along vertical lines of a collar, framed by
  the vectors of the points.

## Main results

* `Canon.DecoratedCobordism.exists_seamGraph`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

open Canon.Skein

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {T T₁ T₂ : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- What the strands cover is read off the picture. -/
lemma strandsAlong_id_eq_image (T : EmbeddedRibbonGraph κ Coupon I M) :
    T.strandsAlong I id univ = (fun d : RibbonPoint κ I M ↦
      ((d.2.2, d.1, (fun a : ℝ ↦ a • (show E from d.2.1.2)) '' Ioi 0) :
        κ × TangentBundle I M × Set E)) '' (RibbonPicture.ofGraph T).1 := by
  have hid : ∀ (m : M) (v : E), (differential I I id m v : E) = v := fun m v ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hray : ∀ (v : E) (ρ : ℝ), 0 < ρ →
      (fun a : ℝ ↦ a • ρ • v) '' Ioi 0 = (fun a : ℝ ↦ a • v) '' Ioi 0 := fun v ρ hρ ↦ by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * ρ, mul_pos ha hρ, mul_smul a ρ v⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a / ρ, div_pos ha hρ,
        (smul_smul (a / ρ) ρ v).trans (congrArg (· • v) (div_mul_cancel₀ a hρ.ne'))⟩
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    refine ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · exact (Bundle.TotalSpace.ext rfl (heq_of_eq (hid _ _).symm))
    · simp only [hid, one_smul]
  · rintro ⟨_, ⟨e, t, ht, ρ, hρ, rfl⟩, rfl⟩
    refine ⟨e, t, ht, mem_univ _, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · exact (Bundle.TotalSpace.ext rfl (heq_of_eq (hid _ _).symm))
    · simp only [hid]
      exact hray _ ρ hρ

omit [FiniteDimensional ℝ E] in
/-- What the strands of the image cover is what those of the graph cover along the map. -/
lemma strandsAlong_map_id (T : EmbeddedRibbonGraph κ Coupon I M) {f : M → N}
    (hf : ContMDiff I I ∞ f) (hi : Injective f) (hd : ∀ x, Injective (mfderiv I I f x)) :
    (T.map hf hi hd).strandsAlong I id univ = T.strandsAlong I f univ := by
  have key : ∀ e, ∀ t ∈ T.domain e, (((T.map hf hi hd).strandColour e,
      ⟨id ((T.map hf hi hd).curve e t), differential I I id ((T.map hf hi hd).curve e t)
        ((T.map hf hi hd).band e t).2⟩,
      (fun a : ℝ ↦ a • differential I I id ((T.map hf hi hd).curve e t)
        ((T.map hf hi hd).velocity e t)) '' Ioi 0) : κ × TangentBundle I N × Set E) =
      (T.strandColour e, ⟨f (T.curve e t), differential I I f (T.curve e t) (T.band e t).2⟩,
        (fun a : ℝ ↦ a • differential I I f (T.curve e t) (T.velocity e t)) '' Ioi 0) := by
    intro e t ht
    simp only [differential, mfderiv_id, T.velocity_map hf hi hd e ht]
    refine Prod.ext ?_ (Prod.ext (T.band_map hf hi hd e t) rfl)
    rcases e with i | i <;> rfl
  ext q
  constructor <;> rintro ⟨e, t, ht, -, rfl⟩
  · exact ⟨e, t, ht, mem_univ _, key e t ht⟩
  · exact ⟨e, t, ht, mem_univ _, (key e t ht).symm⟩

omit [FiniteDimensional ℝ E] in
/-- A graph with the picture of two covers what the two cover. -/
lemma image_and_along_of_picture (hpic : RibbonPicture.ofGraph T =
    (RibbonPicture.ofGraph T₁).union (RibbonPicture.ofGraph T₂)) :
    T.image = T₁.image ∪ T₂.image ∧ T.couponsAlong id = T₁.couponsAlong id ∪ T₂.couponsAlong id ∧
      T.strandsAlong I id univ = T₁.strandsAlong I id univ ∪ T₂.strandsAlong I id univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← RibbonPicture.points_ofGraph, hpic, RibbonPicture.points_union,
      RibbonPicture.points_ofGraph, RibbonPicture.points_ofGraph]
  · have h : ∀ G : EmbeddedRibbonGraph κ Coupon I M,
        G.couponsAlong id = Prod.swap '' (RibbonPicture.ofGraph G).2 := fun G ↦
      range_comp Prod.swap
        fun c ↦ ((fun p : Icc (0 : ℝ × ℝ) 1 ↦ G.coupon c p), G.label c)
    rw [h, h, h]
    exact (congrArg (Prod.swap '' ·) (congrArg Prod.snd hpic)).trans (Set.image_union ..)
  · simp only [strandsAlong_id_eq_image]
    exact (congrArg (_ '' ·) (congrArg Prod.fst hpic)).trans (Set.image_union ..)

end EmbeddedRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- Near a free end at a marked point of `T` the arcs of `G` run in the vertical line over the
point in the collar `c`, framed by the vector of the point times its sign. -/
def DecoratedSurface.EndsAlongLines (T : DecoratedSurface r) {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W]
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W) (c : T.surface.Collar → W) : Prop :=
  ∀ i b e, G.endpoint (i, b) = Sum.inr e → ∀ j,
    (G.edge i ((b : ℕ) : ℝ)).proj = c ((T.point j).proj, 0) →
      ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), ∃ z : EuclideanHalfSpace 1,
        G.edge i u = ⟨c ((T.point j).proj, z),
          differential (collarModel 2) (collarModel 2) c ((T.point j).proj, z)
            (T.strandVector j, 0)⟩

namespace DecoratedCobordism

variable {S T U : DecoratedSurface r}

/-- Arcs with adapted ends at the points of `T`, in either direction, end along the lines of the
collar. -/
theorem _root_.Canon.Bordism.HasAdaptedEnds.endsAlongLines {X : ClosedOrientedManifold 2}
    {B : Bordism X T.surface}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) B.carrier} {starts : Fin T.numPoints → Bool}
    (h : B.HasAdaptedEnds G { T.endPoints with starts := starts }) :
    T.EndsAlongLines G B.outCollar := by
  intro i b e _ j hj
  have : Nonempty T.surface.carrier := ⟨(T.point j).proj⟩
  have hbI := arcEnd_mem_Icc b
  filter_upwards [h.toHasStraightEnds.eventually_line (e := Sum.inr i) (j := j) hbI hj,
    self_mem_nhdsWithin (s := Icc (0 : ℝ) 1)] with u ⟨hu, hu'⟩ huI
  obtain ⟨k, z, -, hk, -⟩ := h.strand (Sum.inr i) u huI hu
  rw [hk, h.toHasStraightEnds.invFun_apply] at hu'
  obtain rfl := T.injective_point hu'
  exact ⟨z, Bundle.TotalSpace.ext hk (heq_of_eq (h.framing (Sum.inr i) u huI k z hk))⟩

/-- The arcs of a cobordism with an adapted collar end along its lines. -/
theorem HasAdaptedCollar.endsAlongLines {W : DecoratedCobordism S T} (h : W.HasAdaptedCollar) :
    T.EndsAlongLines W.graph W.bordism.outCollar :=
  Bordism.HasAdaptedEnds.endsAlongLines (starts := T.sign) h

/-- The arcs of a cobordism with an adapted incoming collar end along its lines. -/
theorem HasAdaptedInCollar.endsAlongLines {W : DecoratedCobordism S T}
    (h : W.HasAdaptedInCollar) : S.EndsAlongLines W.graph W.bordism.inCollar :=
  Bordism.HasAdaptedEnds.endsAlongLines (B := W.bordism.reverse)
    (starts := fun j ↦ !S.sign j) h

section Seam

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y]
  {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W]

/-- The vertical line over a point of the seam `σ`, framed by the vector `v`. -/
def seamLine (σ : Y × ℝ → W) (p : Y) (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    TangentBundle (collarModel 2) W :=
  ⟨σ (p, τ), differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) σ (p, τ) (v, (0 : ℝ))⟩

variable {σ : Y × ℝ → W} (hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ)

include hσ in
lemma contMDiff_seamLine (p : Y) (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ) (collarModel 2).tangent ∞ (seamLine σ p v) := by
  have hι : ContMDiff 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
      fun τ : ℝ ↦ (equivTangentBundleProd (𝓡 2) Y 𝓘(ℝ) ℝ).symm
        ((⟨p, v⟩ : TangentBundle (𝓡 2) Y), (⟨τ, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    contMDiff_equivTangentBundleProd_symm.comp (contMDiff_const.prodMk
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type)))
  exact (hσ.contMDiff.contMDiff_tangentMap (by simp)).comp hι

include hσ in
omit [IsManifold (𝓡 2) ∞ Y] in
/-- An arc that near an end runs on one side along the line of the seam is the line after an
increasing change of parameter, read in the direction given by the side and the end. -/
lemma exists_param_along_seam {γ : ℝ → TangentBundle (collarModel 2) W} {b : Fin 2} {p : Y}
    {v : EuclideanSpace ℝ (Fin 2)} (hγ : IsRegularBand γ (Icc 0 1)) {τ : ℝ → ℝ} {sg : ℝ}
    (hsg : sg = 1 ∨ sg = -1)
    (hτ : ContinuousWithinAt τ (Icc 0 1) ((b : ℕ) : ℝ)) (hτ0 : τ ((b : ℕ) : ℝ) = 0)
    (h : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), 0 ≤ sg * τ u ∧ γ u = seamLine σ p v (τ u)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ x, 0 < deriv α x) ∧ α ((b : ℕ) : ℝ) = 0 ∧
      γ =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)]
        fun u ↦ seamLine σ p v ((if b = 0 then sg else -sg) * α u) := by
  have hbI := arcEnd_mem_Icc b
  obtain ⟨Φ, hΦ, hΦe⟩ := hσ (p, 0)
  set f : ℝ → ℝ := fun u ↦ (Φ.invFun (γ u).proj).2
  have hcurve : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (fun u ↦ (γ u).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj (TangentSpace (collarModel 2))).comp_contMDiffOn hγ.smooth
  have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      0 ≤ sg * f u ∧ γ u = seamLine σ p v (f u) ∧ (γ u).proj ∈ Φ.target := by
    have hpt : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ), ((p, τ u) : Y × ℝ) ∈ Φ.source :=
      ((continuousWithinAt_const (b := p)).prodMk hτ).eventually
        (Φ.open_source.mem_nhds (show (p, τ ((b : ℕ) : ℝ)) ∈ Φ.source by rw [hτ0]; exact hΦ))
    filter_upwards [h, hpt] with u ⟨hu, hu'⟩ hs
    have hp : (γ u).proj = Φ.toPartialEquiv (p, τ u) :=
      (congrArg Bundle.TotalSpace.proj hu').trans (hΦe hs)
    have hf : f u = τ u := by
      show (Φ.invFun (γ u).proj).2 = _
      rw [hp]
      exact congrArg Prod.snd (Φ.left_inv hs)
    exact ⟨hf ▸ hu, hf ▸ hu', hp ▸ Φ.map_source hs⟩
  obtain ⟨O, hO, hbO, hOsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO _ hbO
  set lo := max 0 (((b : ℕ) : ℝ) - δ / 2) with hlo
  set hi := min 1 (((b : ℕ) : ℝ) + δ / 2) with hhi
  have hlt : lo < hi := by
    rw [hlo, hhi, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith [hbI.1, hbI.2]
  have hsub : Icc lo hi ⊆ Icc 0 1 ∩ O := fun u hu ↦
    ⟨⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)])⟩
  have hnhds : Icc lo hi ∈ 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ) := by
    refine mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (Metric.ball_mem_nhds _ (half_pos hδ)))) fun u ⟨hu, hd⟩ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
    exact ⟨max_le hu.1 (by linarith [hd.1]), le_min hu.2 (by linarith [hd.2])⟩
  have hbJ : ((b : ℕ) : ℝ) ∈ Icc lo hi := mem_of_mem_nhdsWithin hbI hnhds
  have hfs : ContDiffOn ℝ ∞ f (Icc lo hi) := by
    refine ContMDiffOn.contDiffOn ?_
    exact contMDiff_snd.comp_contMDiffOn (Φ.contMDiffOn_invFun.comp
      (hcurve.mono fun u hu ↦ (hsub hu).1) fun u hu ↦ (hOsub ⟨(hsub hu).2, (hsub hu).1⟩).2.2)
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn_Icc hlt hfs
  have hgev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      0 ≤ sg * g u ∧ γ u = seamLine σ p v (g u) := by
    filter_upwards [hev, hnhds] with u hu hu'
    rw [hgf hu']
    exact ⟨hu.1, hu.2.1⟩
  have hg0 : g ((b : ℕ) : ℝ) = 0 := by
    rw [hgf hbJ]
    show (Φ.invFun (γ ((b : ℕ) : ℝ)).proj).2 = 0
    rw [show (γ ((b : ℕ) : ℝ)).proj = Φ.toPartialEquiv (p, 0) by
      rw [(h.self_of_nhdsWithin hbI).2, hτ0]; exact hΦe hΦ]
    exact congrArg Prod.snd (Φ.left_inv hΦ)
  set d := deriv g ((b : ℕ) : ℝ)
  have hgd : HasDerivAt g d ((b : ℕ) : ℝ) := (hg.differentiable (by simp) _).hasDerivAt
  -- the core does not stop at the end
  have hd0 : d ≠ 0 := fun h0 ↦ by
    refine hγ.velocityIn_ne_zero hbI ?_
    let L : ℝ → W := fun x ↦ σ (p, x)
    have hL : MDifferentiableAt 𝓘(ℝ) (collarModel 2) L (g ((b : ℕ) : ℝ)) :=
      (hσ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hgm : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) g (Icc 0 1) ((b : ℕ) : ℝ) :=
      hgd.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) :=
      (uniqueDiffOn_Icc one_pos _ hbI).uniqueMDiffWithinAt
    have he : (fun u ↦ (γ u).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] L ∘ g :=
      hgev.mono fun u hu ↦ congrArg Bundle.TotalSpace.proj hu.2
    show mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (γ u).proj) (Icc 0 1) _ (1 : ℝ) = 0
    rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hbI),
      mfderiv_comp_mfderivWithin _ hL hgm hu]
    have hz : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) g (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) = (0 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin]
      refine (fderivWithin_derivWithin (f := g)).trans ?_
      rw [hgd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos _ hbI)]
      exact h0
    exact (congrArg (mfderiv 𝓘(ℝ) (collarModel 2) L (g ((b : ℕ) : ℝ))) hz).trans (map_zero _)
  set cf : ℝ := if b = 0 then sg else -sg with hcf
  have hcc : cf * cf = 1 := by rcases hsg with h | h <;> rw [hcf, h] <;> split_ifs <;> norm_num
  have hpos : 0 < cf * d := by
    rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul (hcc.trans_ne one_ne_zero)) hd0)
      with hneg | hp'
    · exfalso
      have hne : (𝓝[Icc (0 : ℝ) 1 \ {((b : ℕ) : ℝ)}] ((b : ℕ) : ℝ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        have hsub' : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {((b : ℕ) : ℝ)} := fun u hu ↦
          ⟨Ioo_subset_Icc_self hu, fun (e : u = _) ↦ by
            rcases end_eq_zero_or_one b with hb | hb <;> subst hb <;> simp at e <;>
              linarith [hu.1, hu.2]⟩
        exact closure_mono hsub' (by rw [closure_Ioo zero_ne_one]; exact hbI)
      have h1 := EmbeddedRibbonGraph.eventually_same_side
        ((hgd.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).const_mul (-cf))
        (by rw [neg_mul]; exact neg_pos.2 hneg)
      obtain ⟨u, ⟨hu1, hu2, -⟩, hu, hune⟩ :=
        ((((h1.and hgev).filter_mono (nhdsWithin_mono _ sdiff_subset)).and
          (self_mem_nhdsWithin (s := Icc (0 : ℝ) 1 \ {((b : ℕ) : ℝ)}))).exists)
      rcases hu1 with rfl | hu1
      · exact hune rfl
      · obtain ⟨w, hw, hcw⟩ : ∃ w, 0 ≤ w ∧ cf * (u - ((b : ℕ) : ℝ)) = sg * w := by
          rcases end_eq_zero_or_one b with hb | hb
          · exact ⟨u, hu.1, by simp [hcf, hb]⟩
          · exact ⟨1 - u, sub_nonneg.2 hu.2, by simp [hcf, hb]; ring⟩
        rw [hg0, mul_zero, sub_zero] at hu1
        have h2 : -cf * g u * (u - ((b : ℕ) : ℝ)) = -(sg * g u * w) := by
          linear_combination (-g u) * hcw
        rw [h2] at hu1
        linarith [mul_nonneg hu2 hw]
    · exact hp'
  obtain ⟨F, hF, hF', hFe⟩ := exists_increasing_of_germ (f := fun u ↦ cf * g u)
    (Eventually.of_forall fun u ↦ (contDiff_const.mul hg).contDiffAt)
    (by rw [(hgd.const_mul cf).deriv]; exact hpos)
  refine ⟨F, hF, hF', by rw [hFe.self_of_nhds]; show cf * g _ = 0; rw [hg0, mul_zero], ?_⟩
  filter_upwards [hgev, nhdsWithin_le_nhds hFe] with u hu hu'
  rw [hu.2, hu', ← mul_assoc, hcc, one_mul]

omit [IsManifold (𝓡 2) ∞ Y] [IsManifold (collarModel 2) ∞ W] in
/-- A point of a collar carried to the seam along a side of sign `sg`. -/
lemma differential_of_collar_to_seam {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 2) ∞ M] {c : Y × EuclideanHalfSpace 1 → M} {j : M → W}
    (hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ)
    (hc : MDifferentiable (collarModel 2) (collarModel 2) c)
    (hj : MDifferentiable (collarModel 2) (collarModel 2) j) {sg : ℝ}
    (he : ∀ y z, j (c (y, z)) = σ (y, sg * halfLineCoord z)) (y : Y) (z : EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (⟨j (c (y, z)), differential (collarModel 2) (collarModel 2) j (c (y, z))
        (differential (collarModel 2) (collarModel 2) c (y, z) (v, 0))⟩ :
      TangentBundle (collarModel 2) W) = seamLine σ y v (sg * halfLineCoord z) := by
  let ψ : Y × EuclideanHalfSpace 1 → Y × ℝ := fun q ↦ (q.1, sg * halfLineCoord q.2)
  have hk : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun x ↦ sg * halfLineCoord x) z :=
    (show DifferentiableAt ℝ (fun x : ℝ ↦ sg * x) (halfLineCoord z) by
      fun_prop).mdifferentiableAt.comp z
        (CollarStretch.hasMFDerivAt_halfLineCoord z).mdifferentiableAt
  have hψ : HasMFDerivAt (collarModel 2) ((𝓡 2).prod 𝓘(ℝ)) ψ (y, z)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun x ↦ sg * halfLineCoord x) z)) := by
    exact (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡∂ 1) (y, z)).prodMk
      (HasMFDerivAt.comp (f := @Prod.snd Y (EuclideanHalfSpace 1)) (y, z) hk.hasMFDerivAt
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡∂ 1) (y, z)))
  have h1 : mfderiv (collarModel 2) (collarModel 2) (j ∘ c) (y, z) =
      mfderiv (collarModel 2) (collarModel 2) (σ ∘ ψ) (y, z) := by
    rw [show j ∘ c = σ ∘ ψ from funext fun q ↦ he q.1 q.2]
  rw [mfderiv_comp _ (hj _) (hc _),
    mfderiv_comp _ (hσ.mdifferentiable (by simp) _) hψ.mdifferentiableAt, hψ.mfderiv] at h1
  refine Bundle.TotalSpace.ext (he y z) (heq_of_eq ?_)
  refine (DFunLike.congr_fun h1 (v, (0 : EuclideanSpace ℝ (Fin 1)))).trans ?_
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) σ (y, sg * halfLineCoord z)
    (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun x ↦ sg * halfLineCoord x) z 0) = _
  rw [map_zero]
  rfl

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel 2) ∞ M]
  {G₀ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) M}
  {j : M → W} (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) (hji : Injective j)
  (hjd : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j x))

include hj hji hjd in
/-- A marked end carried by an immersion is a marked end of any graph that has it as an end. -/
lemma isMarkedEnd_of_endsAs {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → M}
    (hface : MDifferentiable (𝓡 2) (collarModel 2) face)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) W}
    {p : TangentBundle (𝓡 2) X} {sn : Bool} {c : UnrolledWeightModule r} {k' : Fin G.numEnds}
    {k : Fin G₀.numEnds} (he : G.EndsAs (G₀.map hj hji hjd) k' k)
    (hm : IsMarkedEnd G₀ face p sn c (G₀.freeEnd k).1 (G₀.freeEnd k).2) :
    IsMarkedEnd G (j ∘ face) p sn c (G.freeEnd k').1 (G.freeEnd k').2 := by
  obtain ⟨hb, hcol, hedge, a', ha', hvel⟩ := he
  obtain ⟨hm₁, hm₂, hm₃, a, ha, hm₄⟩ := hm
  have hbI := arcEnd_mem_Icc (G₀.freeEnd k).2
  have hd : ∀ w, (differential (𝓡 2) (collarModel 2) (j ∘ face) p.proj w :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) j (face p.proj)
        (differential (𝓡 2) (collarModel 2) face p.proj w) := fun w ↦ by
    rw [differential, mfderiv_comp _ (hj.mdifferentiable (by simp) _) (hface _)]
    rfl
  refine ⟨hcol.trans hm₁, ?_, ?_, a, ha, ?_⟩
  · rw [hedge]
    exact congrArg j hm₂
  · rintro ⟨w, hw⟩
    rw [hd] at hw
    have hv : (G.velocity (Sum.inr (G.freeEnd k').1) (((G.freeEnd k').2 : ℕ) : ℝ) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) j (face p.proj)
          (a' • G₀.velocity (Sum.inr (G₀.freeEnd k).1) (((G₀.freeEnd k).2 : ℕ) : ℝ)) := by
      rw [map_smul]
      refine hvel.trans (congrArg (a' • ·) ?_)
      refine (G₀.velocity_map hj hji hjd (Sum.inr (G₀.freeEnd k).1) hbI).trans ?_
      show differential (collarModel 2) (collarModel 2) j
        (G₀.edge (G₀.freeEnd k).1 (((G₀.freeEnd k).2 : ℕ) : ℝ)).proj _ = _
      rw [hm₂]
    have h1 := hjd _ (hw.trans hv)
    exact hm₃ ⟨a'⁻¹ • w, by rw [map_smul, h1, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]⟩
  · rw [hedge]
    show differential (collarModel 2) (collarModel 2) j
      (G₀.edge (G₀.freeEnd k).1 (((G₀.freeEnd k).2 : ℕ) : ℝ)).proj
        (G₀.edge (G₀.freeEnd k).1 (((G₀.freeEnd k).2 : ℕ) : ℝ)).2 = _
    rw [hm₄, hm₂, map_smul]
    exact congrArg (a • ·) (hd _).symm

include hj hji hjd in
/-- An end at a marked point, carried to the seam, runs along its line. -/
lemma exists_param_at_seam {T : DecoratedSurface r} {c : T.surface.Collar → M}
    (hc : IsOpenEmbedding c) (hcd : MDifferentiable (collarModel 2) (collarModel 2) c)
    (hlines : T.EndsAlongLines G₀ c) {σ : T.surface.carrier × ℝ → W}
    (hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ) {sg : ℝ}
    (hsg : sg = 1 ∨ sg = -1) (he : ∀ y z, j (c (y, z)) = σ (y, sg * halfLineCoord z))
    {k : Fin G₀.numEnds} {q : Fin T.numPoints} (hk : G₀.freePoint k = c ((T.point q).proj, 0)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ x, 0 < deriv α x) ∧
      α (((G₀.freeEnd k).2 : ℕ) : ℝ) = 0 ∧
      (G₀.map hj hji hjd).edge (G₀.freeEnd k).1
        =ᶠ[𝓝[Icc (0 : ℝ) 1] (((G₀.freeEnd k).2 : ℕ) : ℝ)]
        fun u ↦ seamLine σ (T.point q).proj (T.strandVector q)
          ((if (G₀.freeEnd k).2 = 0 then sg else -sg) * α u) := by
  have : Nonempty T.surface.carrier := ⟨(T.point q).proj⟩
  set i := (G₀.freeEnd k).1
  set b := (G₀.freeEnd k).2
  let τ : ℝ → ℝ := fun u ↦ sg * halfLineCoord (invFun c (G₀.edge i u).proj).2
  have hbI := arcEnd_mem_Icc b
  have hinv : ∀ q, invFun c (c q) = q := leftInverse_invFun hc.injective
  have hcont : ContinuousAt (invFun c) (c ((T.point q).proj, 0)) := by
    rw [← hc.continuousAt_iff (g := invFun c)]
    rw [show invFun c ∘ c = id from funext hinv]
    exact continuousAt_id
  refine exists_param_along_seam hσ (p := (T.point q).proj) (v := T.strandVector q)
    ⟨(G₀.map hj hji hjd).smooth_edge i, (G₀.map hj hji hjd).independent_edge i⟩ (τ := τ) hsg
    ?_ ?_ ?_
  · refine continuousWithinAt_const.mul (continuous_halfLineCoord.continuousAt.comp_continuousWithinAt
      (continuous_snd.continuousAt.comp_continuousWithinAt ?_))
    have hk' : G₀.curve (Sum.inr i) ((b : ℕ) : ℝ) = c ((T.point q).proj, 0) := hk
    exact (hk' ▸ hcont :
      ContinuousAt (invFun c) (G₀.curve (Sum.inr i) ((b : ℕ) : ℝ))).comp_continuousWithinAt
        ((G₀.contMDiffOn_curve (Sum.inr i)) _ hbI).continuousWithinAt
  · show sg * halfLineCoord (invFun c (G₀.freePoint k)).2 = 0
    rw [hk, hinv, halfLineCoord_zero, mul_zero]
  · filter_upwards [hlines i b k (G₀.endpoint_freeEnd k) q hk] with u ⟨z, hz⟩
    have hτ : τ u = sg * halfLineCoord z := by
      show sg * halfLineCoord (invFun c (G₀.edge i u).proj).2 = _
      rw [hz, hinv]
    refine ⟨?_, ?_⟩
    · rw [hτ, ← mul_assoc]
      rcases hsg with h | h <;> simp [h, halfLineCoord_nonneg]
    · rw [hτ, ← differential_of_collar_to_seam hσ hcd (hj.mdifferentiable (by simp)) he]
      show tangentMap (collarModel 2) (collarModel 2) j (G₀.edge i u) = _
      rw [hz]
      rfl

end Seam

variable (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)
  {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold (collarModel 2) ∞ W]

/-- The graphs of two cobordisms whose strands end along the lines of their collars of the middle
surface, carried into a manifold by two maps under which the collars make up the seam `σ`, make up
one graph, whose free ends are the points of the outer surfaces. -/
theorem exists_seamGraph (h₁ : T.EndsAlongLines M₁.graph M₁.bordism.outCollar)
    (h₂ : T.EndsAlongLines M₂.graph M₂.bordism.inCollar)
    {j₁ : M₁.Carrier → W} {j₂ : M₂.Carrier → W}
    (hj₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁) (hi₁ : Injective j₁)
    (hd₁ : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j₁ x))
    (hj₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₂) (hi₂ : Injective j₂)
    (hd₂ : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j₂ x))
    (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    {σ : T.surface.carrier × ℝ → W}
    (hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ)
    (hσ₁ : ∀ y z, j₁ (M₁.bordism.outCollar (y, z)) = σ (y, -halfLineCoord z))
    (hσ₂ : ∀ y z, j₂ (M₂.bordism.inCollar (y, z)) = σ (y, halfLineCoord z)) :
    ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (collarModel 2) W,
      G.image = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image ∧
      G.couponsAlong id = M₁.graph.couponsAlong j₁ ∪ M₂.graph.couponsAlong j₂ ∧
      G.strandsAlong (collarModel 2) id univ =
        M₁.graph.strandsAlong (collarModel 2) j₁ univ ∪
          M₂.graph.strandsAlong (collarModel 2) j₂ univ ∧
      ∃ e : Fin G.numEnds ≃ Fin S.numPoints ⊕ Fin U.numPoints,
        ∀ i b k, G.endpoint (i, b) = Sum.inr k →
          Sum.elim
            (fun p ↦ IsMarkedEnd G (j₁ ∘ M₁.bordism.inFace) (S.point p) (S.sign p) (S.colour p)
              i b ∧ decide (b = 1) = S.sign p)
            (fun p ↦ IsMarkedEnd G (j₂ ∘ M₂.bordism.outFace) (U.point p) (U.sign p) (U.colour p)
              i b ∧ decide (b = 0) = U.sign p)
            (e k) := by
  classical
  let G₁ := M₁.graph.map hj₁ hi₁ hd₁
  let G₂ := M₂.graph.map hj₂ hi₂ hd₂
  let mid : Fin T.numPoints → W := fun q ↦ σ ((T.point q).proj, 0)
  have ho : ∀ y, j₁ (M₁.bordism.outFace y) = σ (y, 0) := fun y ↦
    (hσ₁ y 0).trans (by rw [halfLineCoord_zero, neg_zero])
  have hi : ∀ y, j₂ (M₂.bordism.inFace y) = σ (y, 0) := fun y ↦
    (hσ₂ y 0).trans (by rw [halfLineCoord_zero])
  have hmeet : G₁.image ∩ G₂.image ⊆ range mid := by
    rintro x ⟨hx₁, hx₂⟩
    rw [show G₁.image = _ from M₁.graph.image_map hj₁ hi₁ hd₁] at hx₁
    rw [show G₂.image = _ from M₂.graph.image_map hj₂ hi₂ hd₂] at hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨a', ⟨y, rfl⟩, hy⟩ := hn.subset ⟨mem_range_self a, image_subset_range _ _ hx₂⟩
    obtain rfl := hi₁ hy
    obtain ⟨q, rfl⟩ : y ∈ T.points := by_contra fun h ↦ M₁.outFace_notMem_image h ha
    exact ⟨q, (ho _).symm⟩
  have hk₁ : ∀ e, Sum.elim
      (fun p ↦ IsMarkedEnd M₁.graph M₁.bordism.inFace (S.point p) (S.sign p) (S.colour p)
        (M₁.graph.freeEnd e).1 (M₁.graph.freeEnd e).2 ∧
          decide ((M₁.graph.freeEnd e).2 = 1) = S.sign p)
      (fun p ↦ IsMarkedEnd M₁.graph M₁.bordism.outFace (T.point p) (T.sign p) (T.colour p)
        (M₁.graph.freeEnd e).1 (M₁.graph.freeEnd e).2 ∧
          decide ((M₁.graph.freeEnd e).2 = 0) = T.sign p)
      (M₁.endEquiv e) := fun e ↦ M₁.isMarkedEnd _ _ e (M₁.graph.endpoint_freeEnd e)
  have hk₂ : ∀ e, Sum.elim
      (fun p ↦ IsMarkedEnd M₂.graph M₂.bordism.inFace (T.point p) (T.sign p) (T.colour p)
        (M₂.graph.freeEnd e).1 (M₂.graph.freeEnd e).2 ∧
          decide ((M₂.graph.freeEnd e).2 = 1) = T.sign p)
      (fun p ↦ IsMarkedEnd M₂.graph M₂.bordism.outFace (U.point p) (U.sign p) (U.colour p)
        (M₂.graph.freeEnd e).1 (M₂.graph.freeEnd e).2 ∧
          decide ((M₂.graph.freeEnd e).2 = 0) = U.sign p)
      (M₂.endEquiv e) := fun e ↦ M₂.isMarkedEnd _ _ e (M₂.graph.endpoint_freeEnd e)
  have hjoin : ∀ x ∈ range mid, (∃ k, G₁.freePoint k = x) ∧ (∃ k, G₂.freePoint k = x) ∧
      ∃ a b, (G₁.arrangement.sum G₂.arrangement).IsJunction a b ∧
        (G₁.arrangement.sum G₂.arrangement).endPoint (a, 1) = x := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨k, hk⟩ := M₁.endEquiv.surjective (Sum.inr q)
    obtain ⟨l, hl⟩ := M₂.endEquiv.surjective (Sum.inl q)
    have hkm := hk₁ k
    have hlm := hk₂ l
    simp only [hk, hl, Sum.elim_inr, Sum.elim_inl] at hkm hlm
    obtain ⟨⟨hc₁, hp₁, -⟩, hs₁⟩ := hkm
    obtain ⟨⟨hc₂, hp₂, -⟩, hs₂⟩ := hlm
    have hx₁ : G₁.freePoint k = mid q := (congrArg j₁ hp₁).trans (ho _)
    have hx₂ : G₂.freePoint l = mid q := (congrArg j₂ hp₂).trans (hi _)
    refine ⟨⟨k, hx₁⟩, ⟨l, hx₂⟩, ?_⟩
    obtain ⟨α, hα, hα', hα0, hαe⟩ := exists_param_at_seam hj₁ hi₁ hd₁
      M₁.bordism.isOpenEmbedding_outCollar
      (M₁.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)) h₁ hσ
      (sg := -1) (.inr rfl) (fun y z ↦ by rw [hσ₁, neg_one_mul]) (k := k) (q := q) hp₁
    obtain ⟨β, hβ, hβ', hβ0, hβe⟩ := exists_param_at_seam hj₂ hi₂ hd₂
      M₂.bordism.isOpenEmbedding_inCollar
      (M₂.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)) h₂ hσ
      (sg := 1) (.inl rfl) (fun y z ↦ by rw [hσ₂, one_mul]) (k := l) (q := q) hp₂
    have hsm : ∀ a : ℝ, ∀ᶠ u in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) (collarModel 2).tangent ∞
        (fun u ↦ seamLine σ (T.point q).proj (T.strandVector q) (a * u)) u := fun a ↦
      Eventually.of_forall fun u ↦ ((contMDiff_seamLine hσ _ _).comp
        (contDiff_const.mul contDiff_id).contMDiff).contMDiffAt
    rcases end_eq_zero_or_one (M₁.graph.freeEnd k).2 with hb | hb <;>
      rcases end_eq_zero_or_one (M₂.graph.freeEnd l).2 with hb' | hb' <;>
      rw [hb] at hs₁ hα0 hαe <;> rw [hb'] at hs₂ hβ0 hβe <;>
      simp at hs₁ hs₂ hα0 hαe hβ0 hβe
    · exact absurd (hs₁.symm.trans hs₂) (by decide)
    · refine ⟨.inr (M₂.graph.freeEnd l).1, .inl (M₁.graph.freeEnd k).1,
        ⟨fun u ↦ seamLine σ (T.point q).proj (T.strandVector q) (-1 * u), β, α,
          hc₂.trans hc₁.symm, hsm _, hβ, hβ', hβ0, hα, hα', hα0,
          (by simpa [G₂] using hβe : G₂.edge _ =ᶠ[_] _),
          (by simpa [G₁] using hαe : G₁.edge _ =ᶠ[_] _)⟩, ?_⟩
      rw [← hx₂]
      show (G₂.edge (M₂.graph.freeEnd l).1 ((((1 : Fin 2)) : ℕ) : ℝ)).proj =
        (G₂.edge (M₂.graph.freeEnd l).1 (((M₂.graph.freeEnd l).2 : ℕ) : ℝ)).proj
      rw [hb']
    · refine ⟨.inl (M₁.graph.freeEnd k).1, .inr (M₂.graph.freeEnd l).1,
        ⟨fun u ↦ seamLine σ (T.point q).proj (T.strandVector q) (1 * u), α, β,
          hc₁.trans hc₂.symm, hsm _, hα, hα', hα0, hβ, hβ', hβ0,
          (by simpa [G₁] using hαe : G₁.edge _ =ᶠ[_] _),
          (by simpa [G₂] using hβe : G₂.edge _ =ᶠ[_] _)⟩, ?_⟩
      rw [← hx₁]
      show (G₁.edge (M₁.graph.freeEnd k).1 ((((1 : Fin 2)) : ℕ) : ℝ)).proj =
        (G₁.edge (M₁.graph.freeEnd k).1 (((M₁.graph.freeEnd k).2 : ℕ) : ℝ)).proj
      rw [hb]
    · exact absurd (hs₁.symm.trans hs₂) (by decide)
  obtain ⟨G, hpic, e, hends⟩ :=
    EmbeddedRibbonGraph.exists_graph_of_meeting G₁ G₂ hmeet hjoin
  obtain ⟨himg, hcoup, hstr⟩ := EmbeddedRibbonGraph.image_and_along_of_picture hpic
  refine ⟨G, ?_, hcoup, ?_, ?_⟩
  · rw [himg]
    exact congrArg₂ (· ∪ ·) (M₁.graph.image_map hj₁ hi₁ hd₁) (M₂.graph.image_map hj₂ hi₂ hd₂)
  · rw [hstr]
    exact congrArg₂ (· ∪ ·) (M₁.graph.strandsAlong_map_id hj₁ hi₁ hd₁)
      (M₂.graph.strandsAlong_map_id hj₂ hi₂ hd₂)
  -- the free ends off the middle points are those of the outer surfaces
  let P : Fin M₁.graph.numEnds ⊕ Fin M₂.graph.numEnds → W :=
    Sum.elim G₁.freePoint G₂.freePoint
  let out : Fin S.numPoints ⊕ Fin U.numPoints → Fin M₁.graph.numEnds ⊕ Fin M₂.graph.numEnds :=
    Sum.map (fun p ↦ M₁.endEquiv.symm (Sum.inl p)) fun p ↦ M₂.endEquiv.symm (Sum.inr p)
  have hout : ∀ s, P (out s) ∉ range mid := by
    rintro (p | p) ⟨q, hq⟩
    · have h := hk₁ (M₁.endEquiv.symm (Sum.inl p))
      rw [Equiv.apply_symm_apply] at h
      exact M₁.bordism.inFace_ne_outFace _ _
        (hi₁ ((congrArg j₁ h.1.2.1).symm.trans (hq.symm.trans (ho _).symm)))
    · have h := hk₂ (M₂.endEquiv.symm (Sum.inr p))
      rw [Equiv.apply_symm_apply] at h
      exact M₂.bordism.inFace_ne_outFace _ _
        (hi₂ ((congrArg j₂ h.1.2.1).symm.trans (hq.symm.trans (hi _).symm))).symm
  have hbij : Bijective fun s ↦
      (⟨out s, hout s⟩ : {k // Sum.elim G₁.freePoint G₂.freePoint k ∉ range mid}) := by
    refine ⟨fun s s' h ↦ (Injective.sumMap (M₁.endEquiv.symm.injective.comp Sum.inl_injective)
      (M₂.endEquiv.symm.injective.comp Sum.inr_injective)) (congrArg Subtype.val h), ?_⟩
    rintro ⟨k | k, hk⟩
    · rcases hq : M₁.endEquiv k with p | q
      · exact ⟨.inl p, Subtype.ext (congrArg Sum.inl (M₁.endEquiv.symm_apply_eq.2 hq.symm))⟩
      · have h := hk₁ k
        rw [hq] at h
        exact absurd ⟨q, ((congrArg j₁ h.1.2.1).trans (ho _)).symm⟩ hk
    · rcases hq : M₂.endEquiv k with q | p
      · have h := hk₂ k
        rw [hq] at h
        exact absurd ⟨q, ((congrArg j₂ h.1.2.1).trans (hi _)).symm⟩ hk
      · exact ⟨.inr p, Subtype.ext (congrArg Sum.inr (M₂.endEquiv.symm_apply_eq.2 hq.symm))⟩
  refine ⟨e.trans (Equiv.ofBijective _ hbij).symm, fun i b k hik ↦ ?_⟩
  have hk := hends k
  obtain ⟨s, hs⟩ := hbij.2 (e k)
  have hsk : e.trans (Equiv.ofBijective _ hbij).symm k = s := by
    show (Equiv.ofBijective _ hbij).symm (e k) = s
    rw [← hs]
    exact (Equiv.ofBijective _ hbij).symm_apply_apply s
  rw [hsk]
  rw [← hs] at hk
  have hfe := G.freeEnd_eq hik
  rcases s with p | p
  · have h := hk₁ (M₁.endEquiv.symm (Sum.inl p))
    rw [Equiv.apply_symm_apply] at h
    have hm := isMarkedEnd_of_endsAs hj₁ hi₁ hd₁
      ((M₁.bordism.isLocalDiffeomorph_inCollar.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) hk h.1
    have hb := hk.1
    rw [hfe] at hm hb
    exact ⟨hm, by rw [show b = _ from hb]; exact h.2⟩
  · have h := hk₂ (M₂.endEquiv.symm (Sum.inr p))
    rw [Equiv.apply_symm_apply] at h
    have hm := isMarkedEnd_of_endsAs hj₂ hi₂ hd₂
      ((M₂.bordism.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) hk h.1
    have hb := hk.1
    rw [hfe] at hm hb
    exact ⟨hm, by rw [show b = _ from hb]; exact h.2⟩

end DecoratedCobordism

end Canon

end
