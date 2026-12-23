/-
The ribbon tangle traced out by an isotopy of embeddings of a surface, after Cooke, Excision of
skein categories and factorisation homology, Section 2.
-/
import Canon.RibbonGraph.Skein
import Canon.RibbonGraph.Surface.BoundaryMap
import Canon.Lemmas.RibbonGraph.Surface.FamilyTangent
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# The ribbon tangle traced out by an isotopy

An isotopy `σ` of embeddings of a surface moves each framed point `p` of an object `m` of the
skein category along the curve `t ↦ σ_t p`. Drawn in the thickened surface at the height `t`,
these curves are the strands of a ribbon tangle from the image of `m` under `σ_0` to its image
under `σ_1`, and the tangle is a morphism of the skein category.

The ribbons of a diagram are vertical near their ends. So the strand over `p` is drawn in the
time `RibbonGraphB.SkeinCat.traced.time`, which stands still near the two ends.

## Main definitions

* `RibbonGraphB.SkeinCat.traced.time`: the time of the isotopy at a height.
* `RibbonGraphB.SkeinCat.traced.strand`, `RibbonGraphB.SkeinCat.traced.framing`: the strand
  traced on a point, and the framing vectors along it.
* `RibbonGraphB.SurfaceDiagram.trace`: the ribbon diagram of the strands traced on the points of
  a boundary by a smooth isotopy.
* `RibbonGraphB.SkeinCat.traced`: the morphism of the skein category traced out by an isotopy
  on an object.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

namespace SkeinCat

/-- The time of the isotopy at the height `s` of the traced tangle: a smooth non-decreasing
function of `s` with values in `[0, 1]` that is `0` exactly for `s ≤ 1 / 3` and `1` exactly for
`s ≥ 2 / 3`. -/
def traced.time (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 1)

/-- The strand traced by the family `σ` of maps of the surface on the point `p`: at the height
`s` it is at the point `σ t p`, for the time `t` of the height `s`. -/
def traced.strand (σ : ℝ → M → M) (p : M) (s : ℝ) : M × ℝ :=
  (σ (traced.time s) p, s)

/-- The framing vector at the height `s` of the strand traced by the family `σ` on the point
framed by the tangent vector `ξ`: the image of `ξ` under the differential of `σ t`, for the
time `t` of the height `s`, with no component along the line. -/
def traced.framing (σ : ℝ → M → M) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (traced.time s)) ξ.proj ξ.snd : ℝ × ℝ).1,
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (traced.time s)) ξ.proj ξ.snd : ℝ × ℝ).2, 0)

/-- The time of the traced tangle is a smooth function of the height. -/
theorem traced.contDiff_time : ContDiff ℝ ∞ traced.time :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The time of the traced tangle lies in `[0, 1]`. -/
theorem traced.time_mem_Icc (s : ℝ) : traced.time s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Near the bottom the time of the traced tangle stands still at `0`. -/
theorem traced.time_of_near_bottom {s : ℝ} (hs : s ≤ 1 / 4) : traced.time s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Near the top the time of the traced tangle stands still at `1`. -/
theorem traced.time_of_near_top {s : ℝ} (hs : 3 / 4 ≤ s) : traced.time s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The time of the traced tangle at the height `0` is `0`. -/
theorem traced.time_zero : traced.time 0 = 0 :=
  traced.time_of_near_bottom (by norm_num)

/-- The time of the traced tangle at the height `1` is `1`. -/
theorem traced.time_one : traced.time 1 = 1 :=
  traced.time_of_near_top (by norm_num)

/-- The velocity of a traced strand has the component `1` along the line. -/
theorem traced.spaceDeriv_strand_snd (σ : ℝ → M → M) (p : M) (s : ℝ) :
    (spaceDeriv (traced.strand σ p) s 1).2.2 = 1 := by
  unfold spaceDeriv traced.strand
  simp

end SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}

open SkeinCat in
/-- The ribbon diagram traced out on the boundary `m` by a smooth isotopy `σ` of the surface:
one ribbon over each point of `m`, along the strand traced on the point, with the framing
vectors, the colour and the direction carried along. -/
def SurfaceDiagram.trace (σ : ℝ → M → M)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    SurfaceDiagram U
      (m.map (σ 0) U (hU 0 (left_mem_Icc.2 zero_le_one))
        (hinj 0 (left_mem_Icc.2 zero_le_one)) (hd 0 (left_mem_Icc.2 zero_le_one)))
      (m.map (σ 1) U (hU 1 (right_mem_Icc.2 zero_le_one))
        (hinj 1 (right_mem_Icc.2 zero_le_one)) (hd 1 (right_mem_Icc.2 zero_le_one))) where
  graph := strandsGraph (Nat.card m.pts) fun r => (m.enum r).1.2.2
  colouring := ⟨fun r => (m.enum r).1.2.1, fun c => c.elim0⟩
  strand := fun r => traced.strand σ (m.enum r).1.1.proj
  framing := fun r => traced.framing σ (m.enum r).1.1
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have key : ∃ a' ∈ m.pts, traced.strand σ a'.1.proj (level top) = (a.1.proj, level top) := by
      cases top
      · obtain ⟨a', ha', rfl⟩ : a ∈ (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool =>
            (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) a.1, a.2)) '' m.pts := ha
        refine ⟨a', ha', ?_⟩
        show (σ (traced.time 0) a'.1.proj, (0 : ℝ)) = (σ 0 a'.1.proj, (0 : ℝ))
        rw [traced.time_zero]
      · obtain ⟨a', ha', rfl⟩ : a ∈ (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool =>
            (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) a.1, a.2)) '' m.pts := ha
        refine ⟨a', ha', ?_⟩
        show (σ (traced.time 1) a'.1.proj, (1 : ℝ)) = (σ 1 a'.1.proj, (1 : ℝ))
        rw [traced.time_one]
    obtain ⟨a', ha', h⟩ := key
    refine ⟨(m.enum.symm ⟨a', ha'⟩, top), strandsGraph_isFree _ _ _, ?_⟩
    show traced.strand σ (m.enum (m.enum.symm ⟨a', ha'⟩)).1.1.proj (level top) = _
    rw [Equiv.apply_symm_apply]
    exact h
  plaque_upward := fun c => c.elim0
  strand_contMDiff := fun r =>
    ⟨hσ.comp (traced.contDiff_time.contMDiff.prodMk contMDiff_const), contDiff_id⟩
  framing_contMDiff := fun r =>
    ⟨contMDiff_tangent_of_family hσ traced.contDiff_time (m.enum r).1.1, contDiff_const⟩
  plaque_contMDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    have hv : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ (traced.time s)) (m.enum r).1.1.proj
        (m.enum r).1.1.snd : ℝ × ℝ) ≠ 0 :=
      (map_ne_zero_iff _ (hd _ (traced.time_mem_Icc s) _ (m.mem_surface _ (m.enum r).2))).2
        (m.framing_ne_zero _ (m.enum r).2)
    exact linearIndependent_of_snd_ne_zero
      (by rw [traced.spaceDeriv_strand_snd]; exact one_ne_zero) hv
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    have hs : s = s' := congrArg Prod.snd h
    subst hs
    have h1 : (m.enum r).1.1.proj = (m.enum r').1.1.proj :=
      hinj _ (traced.time_mem_Icc s) (m.mem_surface _ (m.enum r).2)
        (m.mem_surface _ (m.enum r').2) (congrArg Prod.fst h)
    have h2 : (m.enum r).1 = (m.enum r').1 :=
      m.position_injective _ (m.enum r).2 _ (m.enum r').2 h1
    exact ⟨m.enum.injective (Subtype.ext h2), Or.inl rfl⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem := by
    intro r s hs h
    have h0 : s ≠ 0 := h false (strandsGraph_isFree _ _ _)
    have h1 : s ≠ 1 := h true (strandsGraph_isFree _ _ _)
    exact ⟨hU _ (traced.time_mem_Icc s) _ (m.mem_surface _ (m.enum r).2),
      lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    have hdir : (m.enum r).1.2.2 = ((e == (m.enum r).1.2.2) == e) := by
      generalize (m.enum r).1.2.2 = d
      cases e <;> cases d <;> rfl
    cases e
    · refine ⟨false, (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) (m.enum r).1.1, (m.enum r).1.2),
        ⟨(m.enum r).1, (m.enum r).2, rfl⟩, rfl, hdir, ?_, ?_, ?_⟩
      · show (σ (traced.time 0) (m.enum r).1.1.proj, (0 : ℝ)) = (σ 0 (m.enum r).1.1.proj, (0 : ℝ))
        rw [traced.time_zero]
      · show traced.framing σ (m.enum r).1.1 0 = _
        unfold traced.framing
        rw [traced.time_zero]
        rfl
      · have h0 : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), s < 1 / 4 :=
          (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds
        refine h0.mono fun s hs => ?_
        have ht : traced.time s = traced.time 0 := by
          rw [traced.time_of_near_bottom hs.le, traced.time_zero]
        refine ⟨?_, ?_⟩
        · show σ (traced.time s) (m.enum r).1.1.proj = σ 0 (m.enum r).1.1.proj
          rw [ht, traced.time_zero]
        · show traced.framing σ (m.enum r).1.1 s = traced.framing σ (m.enum r).1.1 0
          unfold traced.framing
          rw [ht]
    · refine ⟨true, (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) (m.enum r).1.1, (m.enum r).1.2),
        ⟨(m.enum r).1, (m.enum r).2, rfl⟩, rfl, hdir, ?_, ?_, ?_⟩
      · show (σ (traced.time 1) (m.enum r).1.1.proj, (1 : ℝ)) = (σ 1 (m.enum r).1.1.proj, (1 : ℝ))
        rw [traced.time_one]
      · show traced.framing σ (m.enum r).1.1 1 = _
        unfold traced.framing
        rw [traced.time_one]
        rfl
      · have h1 : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), 3 / 4 < s :=
          (eventually_gt_nhds (by norm_num : (3 / 4 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
        refine h1.mono fun s hs => ?_
        have ht : traced.time s = traced.time 1 := by
          rw [traced.time_of_near_top hs.le, traced.time_one]
        refine ⟨?_, ?_⟩
        · show σ (traced.time s) (m.enum r).1.1.proj = σ 1 (m.enum r).1.1.proj
          rw [ht, traced.time_one]
        · show traced.framing σ (m.enum r).1.1 s = traced.framing σ (m.enum r).1.1 1
          unfold traced.framing
          rw [ht]


namespace SkeinCat

variable [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The ribbon tangle traced out on the object `m` of the skein category of the surface `U` by
the smooth isotopy `σ`, a smooth family of maps `σ t` which, for `t ∈ [0, 1]`, send `U` into `U`
injectively and with injective differentials: the morphism `r_{σ,m}` from the image of `m` under
`σ 0` to its image under `σ 1`.

It is the morphism of the ribbon diagram `RibbonGraphB.SurfaceDiagram.trace`, which has no
coupon and one ribbon for each point `p` of `m`: the strand `s ↦ (σ t p, s)`, `s ∈ [0, 1]`,
where `t` is the time of the height `s`. At the height `s` the strand is framed by the image of
the framing of `p` under the differential of `σ t`, and it has the colour and the direction of
`p`; so its ends are the framed points of the images of `m` under `σ 0` and `σ 1`.

See more: cooke-excision-skein-categories p.9
See more: cooke-excision-skein-categories p.9
Convention: the strand over `p` is `s ↦ (σ (τ s) p, s)`, `τ` fixed smooth non-decreasing, `0` for `s ≤ 1/3`, `1` for `s ≥ 2/3`: the source's strand, run to be vertical near its ends as diagram ribbons are. The isotopy is a smooth family for all real times; only times in `[0, 1]` enter. `U` is open in `M`, without boundary: a surface with boundary gets an open collar. -/
def traced (σ : ℝ → M → M)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    (m : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    obj k θ (m.map (σ 0) U (hU 0 (left_mem_Icc.2 zero_le_one))
        (hinj 0 (left_mem_Icc.2 zero_le_one)) (hd 0 (left_mem_Icc.2 zero_le_one))) ⟶
      obj k θ (m.map (σ 1) U (hU 1 (right_mem_Icc.2 zero_le_one))
        (hinj 1 (right_mem_Icc.2 zero_le_one)) (hd 1 (right_mem_Icc.2 zero_le_one))) :=
  homMk k θ (SurfaceDiagram.trace σ hσ hU hinj hd m)

end SkeinCat

end RibbonGraphB
