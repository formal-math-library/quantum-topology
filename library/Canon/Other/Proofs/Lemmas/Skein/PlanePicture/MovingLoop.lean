import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Basic

/-!
# One framed loop moved beside the rest of a link

A framed loop of space is a periodic pair of a point and a vector, the vector nowhere tangent. A
smooth family of framed loops that misses a link moves the union of the link and the loop by
isotopy, whatever the parameters of the components are.

## Main results

* `Canon.Skein.PlanePicture.exists_link_beside`: a link with one more loop;
* `Canon.Skein.PlanePicture.exists_isIsotopic_moving_loop`: the loop moved.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity

/-- A closed curve of space with a vector along it that is nowhere tangent. -/
structure IsFramedLoop (x v : ℝ → E3) : Prop where
  contDiff : ContDiff ℝ ∞ x
  contDiff_frame : ContDiff ℝ ∞ v
  periodic : Periodic x 1
  periodic_frame : Periodic v 1
  inj : ∀ s t, x s = x t → ∃ k : ℤ, t = s + k
  independent : ∀ t, LinearIndependent ℝ ![deriv x t, v t]

/-- The framed points of a framed loop. -/
def loopPoints (x v : ℝ → E3) : Set (TangentBundle (𝓡 3) E3) :=
  range fun t => (⟨x t, v t⟩ : TangentBundle (𝓡 3) E3)

lemma contMDiff_framedPoints {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x v : X → E3}
    (hx : ContDiff ℝ ∞ x) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, X) (𝓡 3).tangent ∞ fun t => (⟨x t, v t⟩ : TangentBundle (𝓡 3) E3) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (hx.prodMk hv).contMDiff

lemma IsFramedLoop.isFramedLinkBand {x v : ℝ → E3} (h : IsFramedLoop x v) :
    IsFramedLinkBand fun _ : Fin 1 => fun t => (⟨x t, v t⟩ : TangentBundle (𝓡 3) E3) :=
  ⟨fun _ => contMDiff_framedPoints h.contDiff h.contDiff_frame,
    fun _ t => congrArg₂ (fun p q : E3 => (⟨p, q⟩ : TangentBundle (𝓡 3) E3)) (h.periodic t)
      (h.periodic_frame t),
    fun i j s t e => ⟨Subsingleton.elim i j, h.inj s t e⟩,
    fun _ t => by
      have e : (curveVelocity (𝓡 3) x t : E3) = deriv x t := curveVelocity_eq_deriv x t
      exact e ▸ h.independent t⟩

/-- The framing of a loop may be scaled. -/
lemma IsFramedLoop.smul_frame {x v : ℝ → E3} (h : IsFramedLoop x v) {r : ℝ} (hr : r ≠ 0) :
    IsFramedLoop x fun t => r • v t := by
  refine ⟨h.contDiff, h.contDiff_frame.const_smul r, h.periodic,
    fun t => congrArg (r • ·) (h.periodic_frame t), h.inj, fun t => ?_⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul] at hab
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (h.independent t) a (b * r) hab
  exact ⟨ha, (mul_eq_zero.1 hb).resolve_right hr⟩

/-- A framed loop as a link. -/
def IsFramedLoop.link {x v : ℝ → E3} (h : IsFramedLoop x v) : FramedLink (𝓡 3) E3 :=
  ⟨1, _, h.isFramedLinkBand⟩

@[simp] lemma IsFramedLoop.support_link {x v : ℝ → E3} (h : IsFramedLoop x v) :
    h.link.support = loopPoints x v := by
  simp only [FramedLink.support, IsFramedLoop.link, iUnion_const]
  rfl

lemma IsFramedLoop.image_link {x v : ℝ → E3} (h : IsFramedLoop x v) :
    h.link.image = range x := by
  rw [FramedLink.image, h.support_link, loopPoints, ← range_comp]
  rfl

/-- A link and a loop that miss each other make a link. -/
theorem exists_link_beside {x v : ℝ → E3} (h : IsFramedLoop x v) (L₀ : FramedLink (𝓡 3) E3)
    (hd : ∀ t, x t ∉ L₀.image) :
    ∃ L : FramedLink (𝓡 3) E3, L.support = L₀.support ∪ loopPoints x v :=
  ⟨L₀.union h.link (Set.disjoint_left.2 fun p hp hx => by
      rw [h.image_link] at hx
      obtain ⟨t, rfl⟩ := hx
      exact hd t hp),
    by rw [FramedLink.support_union, h.support_link]⟩

/-- **A loop moved beside the rest of a link.** -/
theorem exists_isIsotopic_moving_loop {x v : ℝ → ℝ → E3} (hx : ContDiff ℝ ∞ (uncurry x))
    (hv : ContDiff ℝ ∞ (uncurry v)) (h : ∀ s ∈ Icc (0 : ℝ) 1, IsFramedLoop (x s) (v s))
    {L₀ L : FramedLink (𝓡 3) E3} (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, x s t ∉ L₀.image)
    (hL : L.support = L₀.support ∪ loopPoints (x 0) (v 0)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = L₀.support ∪ loopPoints (x 1) (v 1) ∧ L.IsIsotopic L' := by
  let σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 :=
    fun s => ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hb : FramedLink.IsSmoothFamily fun (_ : Fin 1) (p : ℝ × ℝ) =>
      (⟨x (σ p.1) p.2, v (σ p.1) p.2⟩ : TangentBundle (𝓡 3) E3) :=
    ⟨fun _ => contMDiff_framedPoints (hx.comp hσd) (hv.comp hσd),
      fun s => (h _ (hσ s)).isFramedLinkBand⟩
  have hAB := (FramedLink.isSmoothFamily_const L₀).append hb fun s => Set.disjoint_left.2 fun p hp
      hq => by
    obtain ⟨_, t, rfl⟩ := FramedLink.mem_image.1 hq
    exact hd _ (hσ s) t hp
  have hsupp : ∀ s, (hAB.member s).support =
      L₀.support ∪ loopPoints (x (σ s)) (v (σ s)) := fun s => by
    refine Set.ext fun p => ?_
    simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, mem_iUnion, Set.mem_range,
      mem_union, loopPoints]
    constructor
    · rintro ⟨i, t, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, t, by simp⟩
      | right i => exact .inr ⟨t, by simp⟩
    · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Fin.castAdd _ i, t, by simp⟩
      · exact ⟨Fin.natAdd _ 0, t, by simp⟩
  refine ⟨hAB.member 1, ?_, ?_⟩
  · rw [hsupp, show σ 1 = 1 from Real.smoothTransition.one]
  · refine (FramedLink.isIsotopic_of_support_eq ?_).trans _ _ _ hAB.isIsotopic
    rw [hL, hsupp, show σ 0 = 0 from Real.smoothTransition.zero]

/-- A loop moved beside the rest of a link has the same class. -/
theorem exists_mk_eq_moving_loop {x v : ℝ → ℝ → E3} (hx : ContDiff ℝ ∞ (uncurry x))
    (hv : ContDiff ℝ ∞ (uncurry v)) (h : ∀ s ∈ Icc (0 : ℝ) 1, IsFramedLoop (x s) (v s))
    {L₀ L : FramedLink (𝓡 3) E3} (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, x s t ∉ L₀.image)
    (hL : L.support = L₀.support ∪ loopPoints (x 0) (v 0)) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = L₀.support ∪ loopPoints (x 1) (v 1) ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        SkeinModule.mk (standardOrientation 3) R A L' :=
  let ⟨L', hL', hiso⟩ := exists_isIsotopic_moving_loop hx hv h hd hL
  ⟨L', hL', SkeinModule.mk_eq_mk_of_isIsotopic hiso⟩

end Canon.Skein.PlanePicture

end
