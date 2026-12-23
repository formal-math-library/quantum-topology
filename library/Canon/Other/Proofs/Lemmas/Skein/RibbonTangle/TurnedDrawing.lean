import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CommonDrawing

/-!
# Drawings with nothing on the bottom

The half turn of the cube carries boxed tangles and their motions to boxed tangles and motions.
So graphs collared along a turned cube, that agree in it, are isotopic to graphs that show in the
cube one drawing of a sliced diagram with nothing on the bottom, coupons allowed.

## Main results

* `Canon.Skein.RibbonTangle.exists_common_drawing_above`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private lemma contMDiff_halfTurnCube : ContMDiff (𝓡 3) (𝓡 3) ∞ halfTurnCube :=
  contDiff_halfTurnCube.contMDiff

private lemma halfTurnCube_injective : Injective halfTurnCube :=
  LeftInverse.injective halfTurnCube_halfTurnCube

private lemma injective_mfderiv_halfTurnCube (x : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) halfTurnCube x) := by
  have h : HasFDerivAt halfTurnCube (axisScale ![-1, -1, 1]) x := by
    rw [halfTurnCube_eq]
    exact (axisScale _).hasFDerivAt.add_const 0
  rw [mfderiv_eq_fderiv, h.fderiv]
  refine (LeftInverse.injective (g := axisScale ![-1, -1, 1]) fun v => PiLp.ext fun i => ?_ :
    Injective (axisScale ![-1, -1, 1]))
  rw [axisScale_apply, axisScale_apply, ← mul_assoc]
  fin_cases i <;> simp

/-- A tangle after the half turn. -/
private def halfTurned (G : Tangle κ Coupon) : Tangle κ Coupon :=
  G.map contMDiff_halfTurnCube halfTurnCube_injective injective_mfderiv_halfTurnCube

private lemma ofGraph_halfTurned (G : Tangle κ Coupon) :
    RibbonPicture.ofGraph (halfTurned G) = (RibbonPicture.ofGraph G).map halfTurnCube :=
  G.ofGraph_map _ _ _

private lemma halfTurnCube_mem_modelBox {z : Space} (h : z ∈ modelBox) :
    halfTurnCube z ∈ modelBox := fun i => by rw [abs_halfTurnCube]; exact h i

private lemma isBoxed_halfTurned {G : Tangle κ Coupon} {δ : ℝ} (hG : IsBoxed G δ) :
    IsBoxed (halfTurned G) δ where
  pos := hG.pos
  loop_mem i t := ⟨halfTurnCube_mem_modelBox (hG.loop_mem i t).1,
    (abs_halfTurnCube _ 1).trans_lt (hG.loop_mem i t).2⟩
  coupon_mem c p hp := ⟨halfTurnCube_mem_modelBox (hG.coupon_mem c p hp).1,
    (abs_halfTurnCube _ 1).trans_lt (hG.coupon_mem c p hp).2⟩
  edge_mem i t ht := halfTurnCube_mem_modelBox (hG.edge_mem i t ht)
  free_mem i b hb := by
    obtain ⟨h0, h1, h2⟩ := hG.free_mem i b hb
    exact ⟨(abs_halfTurnCube _ 0).trans_lt h0, (abs_halfTurnCube _ 1).trans h1,
      by rw [← abs_eq_zero]; exact (abs_halfTurnCube _ 2).trans (by rw [h2, abs_zero])⟩
  collar i t ht hle := by
    obtain ⟨h2, hv, hf, hcross⟩ := hG.collar i t ht ((abs_halfTurnCube _ 1).symm ▸ hle)
    have hd : ∀ k, speed (halfTurned G) (.inr i) t k =
        (![-1, -1, 1] : Fin 3 → ℝ) k * speed G (.inr i) t k := fun k => by
      rw [← show coord k (tangentMap (𝓡 3) (𝓡 3) halfTurnCube
          ⟨G.curve (.inr i) t, G.velocity (.inr i) t⟩) = speed (halfTurned G) (.inr i) t k from
        congrArg (fun q : Space => q k)
          (G.velocity_map contMDiff_halfTurnCube halfTurnCube_injective
            injective_mfderiv_halfTurnCube (.inr i) ht).symm]
      exact coord_tangentMap_halfTurnCube k _
    have hw : ∀ k, coord k ((halfTurned G).band (.inr i) t) =
        (![-1, -1, 1] : Fin 3 → ℝ) k * coord k (G.band (.inr i) t) := fun k =>
      coord_tangentMap_halfTurnCube k _
    refine ⟨?_, by rw [hd]; simpa using hv, ?_, ?_⟩
    · show halfTurnCube (G.edge i t).proj 2 = 0
      simpa [halfTurnCube] using h2
    · show coord 2 ((halfTurned G).band (.inr i) t) = 0
      rw [hw, show coord 2 (G.band (.inr i) t) = 0 from hf, mul_zero]
    · show 0 < speed (halfTurned G) (.inr i) t 0 * coord 1 ((halfTurned G).band (.inr i) t) -
        speed (halfTurned G) (.inr i) t 1 * coord 0 ((halfTurned G).band (.inr i) t)
      simp only [hd, hw]
      change 0 < speed G (.inr i) t 0 * coord 1 (G.band (.inr i) t) -
        speed G (.inr i) t 1 * coord 0 (G.band (.inr i) t) at hcross
      simp
      linarith

private lemma relIsotopic_halfTurned {G G' : Tangle κ Coupon} (h : RelIsotopic G G') :
    RelIsotopic (halfTurned G) (halfTurned G') := by
  induction h with
  | rel S S' m =>
    obtain ⟨m⟩ := m
    have hT := contMDiff_halfTurnCube.contMDiff_tangentMap (m := ∞) (by simp)
    refine Motion.relIsotopic
      { loop := fun i p => tangentMap (𝓡 3) (𝓡 3) halfTurnCube (m.loop i p)
        edge := fun i p => tangentMap (𝓡 3) (𝓡 3) halfTurnCube (m.edge i p)
        coupon := fun c p => halfTurnCube (m.coupon c p)
        smooth_loop := fun i => hT.comp (m.smooth_loop i)
        smooth_edge := fun i => hT.comp_contMDiffOn (m.smooth_edge i)
        smooth_coupon := fun c => contMDiff_halfTurnCube.comp (m.smooth_coupon c)
        exists_tangle := fun s => ?_
        loop_zero := fun i t => congrArg (tangentMap (𝓡 3) (𝓡 3) halfTurnCube) (m.loop_zero i t)
        edge_zero := fun i t ht =>
          congrArg (tangentMap (𝓡 3) (𝓡 3) halfTurnCube) (m.edge_zero i t ht)
        coupon_zero := fun c p hp => congrArg halfTurnCube (m.coupon_zero c p hp)
        numEnds_eq := m.numEnds_eq
        hasPieces_one := m.hasPieces_one.map contMDiff_halfTurnCube halfTurnCube_injective
          injective_mfderiv_halfTurnCube
        loop_mem := fun i s t => halfTurnCube_mem_modelBox (m.loop_mem i s t)
        edge_mem := fun i s t ht => halfTurnCube_mem_modelBox (m.edge_mem i s t ht)
        coupon_mem := fun c s p hp => halfTurnCube_mem_modelBox (m.coupon_mem c s p hp)
        fixed_ends := ?_ }
    · obtain ⟨U, hU, hp⟩ := m.exists_tangle s
      exact ⟨halfTurned U, hU, hp.map _ _ _⟩
    · obtain ⟨η, hη, hfix⟩ := m.fixed_ends
      exact ⟨η, hη, fun i b hb s t ht hlt =>
        congrArg (tangentMap (𝓡 3) (𝓡 3) halfTurnCube) (hfix i b hb s t ht hlt)⟩
  | refl S => exact .refl _
  | symm S S' _ ih => exact ih.symm
  | trans S S' S'' _ _ ih ih' => exact ih.trans ih'

private lemma relIsotopic_halfTurned_halfTurned {G : Tangle κ Coupon} {δ : ℝ}
    (hG : IsBoxed G δ) : RelIsotopic G (halfTurned (halfTurned G)) := by
  have hid : ∀ b : TangentBundle (𝓡 3) Space,
      tangentMap (𝓡 3) (𝓡 3) halfTurnCube (tangentMap (𝓡 3) (𝓡 3) halfTurnCube b) = b := fun b => by
    rw [← comp_apply (f := tangentMap (𝓡 3) (𝓡 3) halfTurnCube),
      ← tangentMap_comp (contMDiff_halfTurnCube.mdifferentiable (by simp))
        (contMDiff_halfTurnCube.mdifferentiable (by simp)),
      show halfTurnCube ∘ halfTurnCube = id from funext halfTurnCube_halfTurnCube, tangentMap_id]
    rfl
  refine Motion.relIsotopic
    { loop := fun i p => G.loop i p.2
      edge := fun i p => G.edge i p.2
      coupon := fun c p => G.coupon c p.2
      smooth_loop := fun i => (G.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
      smooth_edge := fun i => (G.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn
        fun p hp => hp.2
      smooth_coupon := fun c => (G.smooth_coupon c).comp contDiff_snd.contMDiff
      exists_tangle := fun s => ⟨G, rfl, EmbeddedRibbonGraph.hasPieces_self G⟩
      loop_zero := fun _ _ => rfl
      edge_zero := fun _ _ _ => rfl
      coupon_zero := fun _ _ _ => rfl
      numEnds_eq := rfl
      hasPieces_one := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun i t => hid _, fun i t _ => hid _,
        fun c p _ => halfTurnCube_halfTurnCube _⟩
      loop_mem := fun i _ t => (hG.loop_mem i t).1
      edge_mem := fun i _ t ht => hG.edge_mem i t ht
      coupon_mem := fun c _ p hp => (hG.coupon_mem c p hp).1
      fixed_ends := ⟨1, one_pos, fun _ _ _ _ _ _ _ => rfl⟩ }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}

/-- Graphs collared along a turned cube with one picture in the closed cube are isotopic to graphs
that show there the image of one drawing with nothing on the bottom and are unchanged off the open
cube. -/
theorem exists_common_drawing_above {ι : Type*} [Nonempty ι]
    {T : ι → ClosedEmbeddedRibbonGraph κ Coupon I M} {δ : ℝ} (hφ : IsPositiveEmbedding o φ)
    (hT : ∀ i, IsCollared (φ ∘ halfTurnCube) (T i) δ)
    (h : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph (T j).1).restrict (φ '' closedBox)) :
    ∃ (G : Tangle κ Coupon) (δ' : ℝ) (t : List (TangleEnd κ))
      (d : SlicedTangle κ Coupon [] t),
      IsBoxed G δ' ∧ IsDrawing (RibbonPicture.ofGraph G) d ∧
      HasEnds (RibbonPicture.ofGraph G) (levelSet G 1) t ∧
      ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, (T i).IsIsotopic T' ∧
        (RibbonPicture.ofGraph T'.1).restrict (φ '' closedBox) =
          (RibbonPicture.ofGraph G).map φ ∧
        ∀ U : Set M, Disjoint U (φ '' modelBox) →
          (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U := by
  have hψ := hφ.comp_halfTurnCube
  have hbox : halfTurnCube '' closedBox = closedBox ∧ halfTurnCube '' modelBox = modelBox := by
    constructor <;>
      rw [image_eq_preimage_of_inverse halfTurnCube_halfTurnCube halfTurnCube_halfTurnCube] <;>
      ext z <;> simp [closedBox, modelBox, abs_halfTurnCube]
  have himg : (φ ∘ halfTurnCube) '' closedBox = φ '' closedBox ∧
      (φ ∘ halfTurnCube) '' modelBox = φ '' modelBox := by
    constructor
    · rw [image_comp, hbox.1]
    · rw [image_comp, hbox.2]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨G₀, δ₀, hG₀, hcut⟩ := (hT i₀).exists_isCutOut hψ
  have hG₁ := isBoxed_halfTurned hG₀
  obtain ⟨G, δ', s, t, d, hrel, hG, hd, hs, ht⟩ := hG₁.exists_drawing
  have hbot : levelSet (halfTurned G₀) (-1) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨d', hd', rfl⟩, hz⟩
    rw [ofGraph_halfTurned] at hd'
    obtain ⟨q, hq, rfl⟩ := hd'
    refine (hcut.levelSet_one_eq_empty (hT i₀) hG₀).subset
      (⟨⟨q, hq, rfl⟩, ?_⟩ : q.framed.proj ∈ levelSet G₀ 1)
    change halfTurnCube q.framed.proj 1 = -1 at hz
    simpa [halfTurnCube] using hz
  rw [hrel.levelSet_eq (by norm_num), hbot] at hs
  obtain rfl : s = [] := hs.unique ⟨[], rfl, List.Pairwise.nil, fun z => by simp,
    Set.empty_subset _, by simp⟩
  have hrel' : RelIsotopic G₀ (halfTurned G) :=
    (relIsotopic_halfTurned_halfTurned hG₀).trans (relIsotopic_halfTurned hrel)
  refine ⟨G, δ', t, d, hG, hd, ht, fun i => ?_⟩
  have hc := hcut.of_restrict_eq hψ (hT i₀) (hT i) hG₀ (by rw [himg.1]; exact h i i₀)
  obtain ⟨T', hT', -, heq⟩ := hc.exists_glued hrel'
  refine ⟨T', hT', ?_, fun U hU => ?_⟩
  · rw [← himg.1, heq, hc.union_eq_closed hψ (hT i) hG₀ (isBoxed_halfTurned hG) hrel',
      RibbonPicture.restrict_union,
      RibbonPicture.restrict_eq_empty ((hT i).disjoint_points hc),
      (RibbonPicture.union_empty _).2, RibbonPicture.restrict_eq_self, ofGraph_halfTurned,
      RibbonPicture.map_map _ (contMDiff_halfTurnCube.mdifferentiable (by simp))
        (hψ.2.1.mdifferentiable (by simp)), comp_assoc,
      show halfTurnCube ∘ halfTurnCube = id from funext halfTurnCube_halfTurnCube, comp_id]
    rw [RibbonPicture.points_map]
    exact image_mono (isBoxed_halfTurned hG).points_subset_closedBox
  · rw [heq, RibbonPicture.restrict_union,
      RibbonPicture.restrict_restrict _ (U := ((φ ∘ halfTurnCube) '' modelBox)ᶜ)
        fun z hz => himg.2 ▸ hU.notMem_of_mem_left hz,
      RibbonPicture.restrict_eq_empty (P := RibbonPicture.map _ _) ?_,
      (RibbonPicture.union_empty _).1]
    rw [RibbonPicture.points_map]
    refine hU.symm.mono_left ?_
    rw [← himg.2]
    refine image_mono ?_
    rintro z (hz | hz)
    · rw [restrict_ribbonSet] at hz
      exact hz.2
    · obtain ⟨_, ⟨⟨c, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hz
      exact ((isBoxed_halfTurned hG).coupon_mem c p.1 p.2).1

end Canon.Skein.RibbonTangle

end
