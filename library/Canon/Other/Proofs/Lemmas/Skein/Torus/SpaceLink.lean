import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink

/-!
# Links in the thickened torus with any framing in angle coordinates

A point of space `(angles, height)` with a vector there gives a framed point of the thickened
torus. Every framed link is given by such coordinates of its components and framings.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- The translations of space that fix every point of the thickened torus. -/
def periods : AddSubgroup ((ℝ × ℝ) × ℝ) where
  carrier := {g | g.2 = 0 ∧ ∃ m n : ℤ, g.1 = (m * (2 * π), n * (2 * π))}
  zero_mem' := ⟨rfl, 0, 0, by simp; rfl⟩
  add_mem' := by
    rintro g g' ⟨hg, m, n, h⟩ ⟨hg', m', n', h'⟩
    exact ⟨by simp [hg, hg'], m + m', n + n', by
      rw [Prod.fst_add, h, h', Prod.mk_add_mk]; push_cast; exact Prod.ext (by ring) (by ring)⟩
  neg_mem' := by
    rintro g ⟨hg, m, n, h⟩
    exact ⟨by simp [hg], -m, -n, by rw [Prod.fst_neg, h, Prod.neg_mk]; push_cast; simp⟩

/-- The difference of two points is a period exactly if their images in the torus and their
heights agree. -/
lemma sub_mem_periods_iff {p q : (ℝ × ℝ) × ℝ} :
    q - p ∈ periods ↔ angleMap 1 p.1 = angleMap 1 q.1 ∧ p.2 = q.2 := by
  rw [angleMap_one_eq_iff]
  constructor
  · rintro ⟨h2, m, n, h⟩
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.ext_iff] at h
    simp only [Prod.snd_sub, sub_eq_zero] at h2
    exact ⟨⟨⟨-m, by push_cast; linarith [h.1]⟩, -n, by push_cast; linarith [h.2]⟩, h2.symm⟩
  · rintro ⟨⟨⟨m, hm⟩, n, hn⟩, h2⟩
    refine ⟨by simp [h2], -m, -n, ?_⟩
    push_cast
    exact Prod.ext (by simp only [Prod.fst_sub]; linarith)
      (by simp only [Prod.fst_sub, Prod.snd_sub]; linarith)

lemma isClosed_periods : IsClosed (periods : Set ((ℝ × ℝ) × ℝ)) := by
  have h : (periods : Set ((ℝ × ℝ) × ℝ)) =
      {g | g.2 = 0 ∧ angleMap 1 g.1 = angleMap 1 0} := by
    ext g
    rw [mem_ofPred_eq, SetLike.mem_coe, ← sub_zero g, sub_mem_periods_iff, sub_zero]
    exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
  rw [h]
  exact (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_eq ((contMDiff_angleMap 1).continuous.comp continuous_fst) continuous_const)

/-- The framed point of the thickened torus given by a point of space and a vector there. -/
def spacePoint (p f : (ℝ × ℝ) × ℝ) :
    TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
    (tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) ⟨p.1, f.1⟩, ⟨toHeight p.2, f.2⟩)

lemma spacePoint_proj (p f : (ℝ × ℝ) × ℝ) :
    (spacePoint p f).proj = (angleMap 1 p.1, toHeight p.2) := rfl

/-- With a vertical vector the framed point is that of angle links. -/
lemma spacePoint_vertical (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    spacePoint (v, z) (0, c) = framedPoint c v z := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  exact map_zero _

/-- Moving the point by a period does not change the framed point. -/
lemma spacePoint_congr {p q f : (ℝ × ℝ) × ℝ} (h : q - p ∈ periods) :
    spacePoint q f = spacePoint p f := by
  obtain ⟨h1, h2⟩ := sub_mem_periods_iff.1 h
  refine Bundle.TotalSpace.ext (Prod.ext h1.symm (by rw [spacePoint_proj, spacePoint_proj, h2]))
    (heq_of_eq (Prod.ext ?_ rfl))
  show differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) q.1 f.1 =
    differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) p.1 f.1
  rw [differential_angleMap_eq, differential_angleMap_eq, h1]

/-- Framed points depend smoothly on the point and the vector. -/
lemma contMDiff_spacePoint {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {p f : N → (ℝ × ℝ) × ℝ} (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    (hmem : ∀ x, (p x).2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, N) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)).tangent ∞
      fun x => spacePoint (p x) (f x) := by
  refine contMDiff_equivTangentBundleProd_symm.comp (.prodMk ?_ fun x =>
    (contMDiff_equivTangentBundleProd.comp
      (contMDiff_framedPoint hf.snd.contMDiff hp.fst.contMDiff hp.snd.contMDiff hmem) x).snd)
  have hm : ContMDiff 𝓘(ℝ, N) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun x => (⟨(p x).1, (f x).1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    by
    have h := hp.fst.contMDiff.prodMk hf.fst.contMDiff
    erw [chartedSpaceSelf_prod] at h
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h
  exact ((contMDiff_angleMap 1).contMDiff_tangentMap (m := ∞) (by simp)).comp hm

/-- The velocity of a lifted curve is its derivative. -/
lemma curveVelocity_spacePoint {V : ℝ → (ℝ × ℝ) × ℝ} {F : ℝ → (ℝ × ℝ) × ℝ}
    (hV : ContDiff ℝ ∞ V) (hmem : ∀ t, (V t).2 ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    curveVelocity (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (fun u => (spacePoint (V u) (F u)).proj) t =
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V t).1 (deriv V t).1,
        (deriv V t).2) := by
  have hd : HasDerivAt V (deriv V t) t := (hV.differentiable (by simp) t).hasDerivAt
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V t).1 :=
    (contMDiff_angleMap 1).mdifferentiableAt (by simp)
  have hH : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ fun u => toHeight (V u).2 := by
    rw [contMDiff_iff_val, show (fun u => (toHeight (V u).2 : ℝ)) = fun u => (V u).2 from
      funext fun u => coe_toHeight (hmem u)]
    exact hV.snd.contMDiff
  have hd1 : HasDerivAt (fun u => (V u).1) (deriv V t).1 t :=
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := V t)).comp_hasDerivAt t hd
  have hd2 : HasDerivAt (fun u => (V u).2) (deriv V t).2 t :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := V t)).comp_hasDerivAt t hd
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (V u).1) t :=
    hd1.differentiableAt.mdifferentiableAt
  show mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
    (fun u => ((angleMap 1 ∘ fun u => (V u).1) u, toHeight (V u).2)) t (1 : ℝ) = _
  rw [mfderiv_prodMk (hA.comp t h1) (hH.mdifferentiableAt (by simp)), mfderiv_comp t hA h1,
    mfderiv_eq_fderiv]
  refine Prod.ext ?_ ?_
  · refine congrArg (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V t).1) ?_
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (V u).1) (x := t)).trans hd1.deriv
  · have h2 := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hH.mdifferentiableAt (by simp)) (g := (Subtype.val : openUnitInterval → ℝ))
    rw [show (Subtype.val : openUnitInterval → ℝ) ∘ (fun u => toHeight (V u).2) =
      fun u => (V u).2 from funext fun u => coe_toHeight (hmem u), differential_height,
      mfderiv_eq_fderiv] at h2
    exact (DFunLike.congr_fun h2 (1 : ℝ)).symm.trans
      ((fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (V u).2) (x := t)).trans hd2.deriv)

/-- Lifts to space of the components and framings of a framed link in the thickened torus. -/
structure IsSpaceLink {n : ℕ} (V F : Fin n → ℝ → (ℝ × ℝ) × ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (V i)
  smooth_framing : ∀ i, ContDiff ℝ ∞ (F i)
  height_mem : ∀ i t, (V i t).2 ∈ Ioo (0 : ℝ) 1
  periodic : ∀ i, ∃ w ∈ periods, ∀ t, V i (t + 1) = V i t + w
  periodic_framing : ∀ i, Function.Periodic (F i) 1
  injective : ∀ i j s t, V j t - V i s ∈ periods → i = j ∧ ∃ k : ℤ, t = s + k
  independent : ∀ i t, LinearIndependent ℝ ![deriv (V i) t, F i t]

variable {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ}

lemma IsSpaceLink.deriv_ne_zero (h : IsSpaceLink V F) (i : Fin n) (t : ℝ) : deriv (V i) t ≠ 0 :=
  (h.independent i t).ne_zero 0

lemma IsSpaceLink.isFramedLinkBand (h : IsSpaceLink V F) :
    IsFramedLinkBand fun i t => spacePoint (V i t) (F i t) := by
  refine ⟨fun i => contMDiff_spacePoint (h.smooth i) (h.smooth_framing i) (h.height_mem i),
    fun i t => ?_, fun i j s t hst => ?_, fun i t => ?_⟩
  · obtain ⟨w, hw, hV⟩ := h.periodic i
    show spacePoint (V i (t + 1)) (F i (t + 1)) = _
    rw [h.periodic_framing i t, hV]
    exact spacePoint_congr (by simpa using hw)
  · rw [spacePoint_proj, spacePoint_proj, Prod.ext_iff, Subtype.ext_iff,
      coe_toHeight (h.height_mem i s), coe_toHeight (h.height_mem j t)] at hst
    exact h.injective i j s t (sub_mem_periods_iff.2 hst)
  · rw [curveVelocity_spacePoint (h.smooth i) (h.height_mem i) t]
    let D : (ℝ × ℝ) × ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ :=
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t).1).toLinearMap.prodMap
        LinearMap.id
    have hD : Function.Injective D := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      refine Prod.ext ?_ h2
      exact (by rw [differential_angleMap_eq]; exact (differential_angleMap_bijective _).injective :
        Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t).1)) h1
    have := (h.independent i t).map' D (LinearMap.ker_eq_bot.2 hD)
    show LinearIndependent ℝ (M := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
      ![D (deriv (V i) t), D (F i t)]
    rw [show (![D (deriv (V i) t), D (F i t)] :
        Fin 2 → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
      D ∘ ![deriv (V i) t, F i t] from funext fun j => by fin_cases j <;> rfl]
    exact this

/-- The link with the given lifts to space. -/
def IsSpaceLink.link (h : IsSpaceLink V F) :
    FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) :=
  ⟨n, fun i t => spacePoint (V i t) (F i t), h.isFramedLinkBand⟩

end Canon.Skein.Torus
