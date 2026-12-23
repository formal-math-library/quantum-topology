import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Rescale
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# Scaling the framing of a decorated cobordism

Positive factors on the framing vectors of the graph give a decorated cobordism with the same
class, diffeomorphic to the first: representatives of this kind are what composites are glued
from.

## Main definitions

* `Canon.DecoratedCobordism.rescale`.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_rescale`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
  {f : M.graph.Strand → ℝ → ℝ} (hf : M.graph.IsScaling f)

/-- The complement of the scaled graph in that of the graph. -/
def rescaleComplement : C(↥(M.graph.rescale hf).imageᶜ, M.Complement) :=
  ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 ((Set.ext_iff.1 (M.graph.image_rescale hf) _).2 h)⟩,
    continuous_subtype_val.subtype_mk _⟩

lemma mapsTo_rescaleComplement :
    MapsTo (M.rescaleComplement hf) (Subtype.val ⁻¹' M.basePoints)
      (Subtype.val ⁻¹' M.basePoints) :=
  fun p (hp : p.1 ∈ M.basePoints) ↦ hp

lemma isMarkedEnd_rescale {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → M.Carrier}
    {p : TangentBundle (𝓡 2) X} {s : Bool} {c : UnrolledWeightModule r}
    {i : Fin M.graph.numEdges} {b : Fin 2} (h : IsMarkedEnd M.graph face p s c i b) :
    IsMarkedEnd (M.graph.rescale hf) face p s c i b := by
  obtain ⟨hc, hp, hv, a, ha, hn⟩ := h
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  refine ⟨hc, hp, hv, f (.inr i) ((b : ℕ) : ℝ) * a, mul_pos (hf.pos _ _ hb) ha, ?_⟩
  show f (.inr i) ((b : ℕ) : ℝ) • (M.graph.edge i ((b : ℕ) : ℝ)).2 = _
  rw [mul_smul]
  exact congrArg _ hn

/-- The cobordism with the framing vectors multiplied by positive factors. -/
def rescale : DecoratedCobordism S T where
  bordism := M.bordism
  weight := M.weight
  graph := M.graph.rescale hf
  endEquiv := M.endEquiv
  isMarkedEnd i b e h := by
    have := M.isMarkedEnd i b e h
    generalize M.endEquiv e = p at this ⊢
    rcases p with p | p <;> exact ⟨M.isMarkedEnd_rescale hf this.1, this.2⟩
  image_inter_boundary := by
    rw [M.graph.image_rescale hf]
    exact M.image_inter_boundary
  omega := RelativeCohomologyOne.map (M.rescaleComplement hf) (M.mapsTo_rescaleComplement hf)
    M.omega
  omega_inFace g hg hv := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_inFace ((M.rescaleComplement hf).comp g) (fun _ hx ↦ hg hx) hv)
  omega_outFace g hg hv := (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (M.omega_outFace ((M.rescaleComplement hf).comp g) (fun _ hx ↦ hg hx) hv)
  omega_meridian e γ hγ := by
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
    obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hc, hz⟩, h6⟩ := hγ
    refine (?_ : (M.graph.rescale hf).strandColour e = M.graph.strandColour e) ▸
      M.omega_meridian e ((M.rescaleComplement hf).comp γ) ⟨φ, h1, h2, h3,
        fun x ↦ ((Set.ext_iff.1 (M.graph.image_rescale hf) _).symm.trans (h4 x)),
        ⟨s, hs, hc, fun z ↦ ⟨(hz z).1, (hz z).2.trans (M.graph.curve_rescale hf e _)⟩⟩, h6⟩
    rcases e with e | e <;> rfl
  admissible x hx := by
    rcases M.admissible x hx with ⟨e, he, hm⟩ | ⟨γ, hm, hγ⟩
    · refine Or.inl ⟨e, ?_, ?_⟩
      · rcases e with e | e <;> exact he
      · rwa [M.graph.curve_rescale hf]
    · let back : C(M.Complement, ↥(M.graph.rescale hf).imageᶜ) :=
        ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 ((Set.ext_iff.1 (M.graph.image_rescale hf) _).1 h)⟩,
          continuous_subtype_val.subtype_mk _⟩
      refine Or.inr ⟨back.comp γ, hm, fun m ↦ ?_⟩
      rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
      exact hγ m

/-- Scaling the framing gives a diffeomorphic cobordism. -/
theorem isDiffeomorphic_rescale : M.IsDiffeomorphic (M.rescale hf) := by
  have hd : ∀ (x : M.Carrier) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (differential (collarModel 2) (collarModel 2) id x v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = v := fun x v ↦ by
    rw [differential, mfderiv_id]
    rfl
  -- the deformation of the framing of a strand
  let F : M.graph.Strand → ℝ × ℝ → TangentBundle (collarModel 2) M.Carrier :=
    fun a q ↦ scaleVec ((1 - q.1) + q.1 * f a q.2) (M.graph.band a q.2)
  have hF : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ M.graph.domain a,
      0 < (1 - q.1) + q.1 * f a q.2 := by
    rintro a q ⟨hu, ht⟩
    have := hf.pos a q.2 ht
    rcases eq_or_lt_of_le hu.2 with h | h
    · simp [h, this]
    · have := mul_nonneg hu.1 this.le
      linarith
  have hsmooth : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ M.graph.domain a,
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ (F a)
        (Icc 0 1 ×ˢ M.graph.domain a) q := by
    intro a q hq
    refine contMDiffWithinAt_scaleVec ?_ (contMDiffWithinAt_iff_contDiffWithinAt.2 ?_)
    · rcases a with i | i
      · exact ((M.graph.isFramedLinkBand.smooth i) q.2).comp_contMDiffWithinAt q
          (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffAt.contMDiffWithinAt
      · exact (M.graph.smooth_edge i q.2 hq.2).comp q
          (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffAt.contMDiffWithinAt fun p hp ↦ hp.2
    · exact (contDiffWithinAt_const.sub contDiffWithinAt_fst).add (contDiffWithinAt_fst.mul
        ((hf.smooth a q.2 hq.2).comp q contDiffWithinAt_snd fun p hp ↦ hp.2))
  have hind : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ M.graph.domain a,
      LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        ![(M.graph.rescale hf).velocity a t,
          ((1 - u) + u * f a t) • (M.graph.band a t).2] := by
    intro a u hu t ht
    rw [M.graph.velocity_rescale hf]
    refine LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_
    have hi : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        ![M.graph.velocity a t, (M.graph.band a t).2] := by
      rcases a with i | i
      · show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
          ![mfderivWithin 𝓘(ℝ) (collarModel 2) (fun v ↦ (M.graph.loop i v).proj) univ t (1 : ℝ),
            (M.graph.loop i t).2]
        rw [mfderivWithin_univ]
        exact M.graph.isFramedLinkBand.independent i t
      · exact M.graph.independent_edge i t ht
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hi x (y * ((1 - u) + u * f a t))
      ((congrArg (x • M.graph.velocity a t + ·) (mul_smul y ((1 - u) + u * f a t)
        ((M.graph.band a t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))).trans hxy)
    exact ⟨hx, (mul_eq_zero.1 hy).resolve_right (hF a (u, t) ⟨hu, ht⟩).ne'⟩
  have hends : ∀ a, ∀ t ∈ M.graph.domain a,
      ((F a (0, t)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) id (M.graph.curve a t)
            (M.graph.band a t).2 ∧
        (F a (1, t)).2 = ((M.graph.rescale hf).band a t).2 := fun a t _ ↦ by
    refine ⟨Eq.trans ?_ (hd _ _).symm, ?_⟩
    · simp [F, scaleVec]
    rw [M.graph.band_rescale hf]
    simp [F, scaleVec]
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun c ↦ ⟨id, contDiff_id, bijOn_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun i ↦ ?_, fun i ↦ ?_⟩,
    ⟨fun p ↦ ⟨p.1, fun h ↦ p.2 ((Set.ext_iff.1 (M.graph.image_rescale hf) _).1 h)⟩,
      continuous_subtype_val.subtype_mk _⟩, fun _ hp ↦ hp, fun _ ↦ rfl, ?_⟩
  · refine ⟨CircleReparam.id, F (.inl i), ⟨fun _ _ ↦ rfl, hsmooth _, fun u hu t ht ↦
      ⟨rfl, hind _ u hu t ht⟩, hends _, fun u _ t h ↦ h.elim⟩, fun u t ↦ ?_⟩
    show scaleVec _ (M.graph.loop i (t + 1)) = scaleVec _ (M.graph.loop i t)
    rw [hf.periodic i t, M.graph.isFramedLinkBand.periodic i t]
  · refine ⟨IntervalReparam.id, F (.inr i), fun _ _ ↦ rfl, hsmooth _, fun u hu t ht ↦
      ⟨rfl, hind _ u hu t ht⟩, hends _, fun u hu t ht ↦ ?_⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine ⟨(1 - u) + u * f (.inr i) t, hF _ (u, t) ⟨hu, ht'⟩, ?_⟩
    simp [F, scaleVec]
    rfl
  · exact (RelativeCohomologyOne.map_map _ _ _ _ M.omega).trans
      (RelativeCohomologyOne.map_id _)

end Canon.DecoratedCobordism

end
