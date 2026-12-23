import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.CompanionTube
import Canon.Lemmas.Port.Knot.CompanionTorus.InjectiveTorus
import Canon.Lemmas.Port.Manifold.Smoothing.Straightening
import Canon.Port.CompanionTorus.Statements

/-!
# Companion tori are incompressible off a pattern: proof

The companion torus is first shrunk towards its core,
so that its tube extends to an open embedding of `S¹ × ℂ`; the boundary torus is homotopic to the
shrunk one off the pattern.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace Port

-- the imports of the proof put another path to the norm of `ℂ` first; the statement's is kept
attribute [local instance 10000] NormedField.toNormedCommRing
attribute [local instance 10001] Real.normedCommRing
attribute [local instance 10002] chartedSpaceSelf

/-- An injectivity statement on fundamental groups for the boundary torus of a tube with knotted
core, for any embedded tube. -/
private theorem injective_map_companion
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsEmbedding ν) (hC : Knot.IsKnotted (ν '' {p | (p.2 : ℂ) = 0}))
    {P : Set (Circle × closedBall (0 : ℂ) 1)} (hP : IsCompact P)
    (hPo : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1)
    (hball : ¬∃ b : EuclideanSpace ℝ (Fin 3) → Circle × closedBall (0 : ℂ) 1,
      IsOpenEmbedding b ∧ P ⊆ range b)
    (ι : C(Circle × Circle, ↥(ν '' P)ᶜ))
    (hι : ∀ x : Circle × Circle, (ι x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (x.1, ⟨(x.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe x.2).le⟩))
    (x : Circle × Circle) : Injective (FundamentalGroup.map ι x) := by
  -- a radius below one beyond the pattern
  obtain ⟨r, hr0, hr1, hPr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ < r := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => absurd hp (notMem_empty p)⟩
    obtain ⟨p, hp, hmax⟩ := hP.exists_isMaxOn hne
      (f := fun p : Circle × closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖) (by fun_prop)
    exact ⟨(‖(p.2 : ℂ)‖ + 1) / 2, by positivity, by linarith [hPo p hp],
      fun q hq => by linarith [show ‖(q.2 : ℂ)‖ ≤ ‖(p.2 : ℂ)‖ from hmax hq, hPo p hp]⟩
  -- the tube shrunk by that radius, and the pattern seen in it
  obtain ⟨f, hf, hfν⟩ := Knot.exists_isOpenEmbedding_shrink hν.continuous hν.injective hr0 hr1
  let s : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun p =>
    (p.1, ⟨r • (p.2 : ℂ), Knot.smul_mem_closedDisc hr0.le hr1.le p.2⟩)
  let shr : Port.SolidTorus → Port.SphereThree := fun p => f (p.1, p.2)
  have hshrs : shr = ν ∘ s := funext hfν
  have hsc : Continuous s := by fun_prop
  let P' := s ⁻¹' P
  have hsP : s '' P' = P := image_preimage_eq_of_subset fun p hp => by
    refine ⟨(p.1, ⟨r⁻¹ • (p.2 : ℂ), ?_⟩), Prod.ext rfl (Subtype.ext ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_le_iff₀ hr0, mul_one]
      exact (hPr p hp).le
    · exact smul_inv_smul₀ hr0.ne' (p.2 : ℂ)
  have himage : shr '' P' = ν '' P := by rw [hshrs, image_comp, hsP]
  have hP' : IsCompact P' := (hP.isClosed.preimage hsc).isCompact
  have hP'o : P' ⊆ Port.SolidTorus.openPart := fun p hp => by
    have h := hPr _ hp
    show ‖(p.2 : ℂ)‖ < 1
    rw [show ((s p).2 : ℂ) = r • (p.2 : ℂ) from rfl, norm_smul, Real.norm_of_nonneg hr0.le] at h
    nlinarith
  have hball' : ¬∃ b : EuclideanSpace ℝ (Fin 3) → Port.SolidTorus,
      IsOpenEmbedding b ∧ P' ⊆ range b := by
    rintro ⟨b, hb, hbP⟩
    refine hball ⟨_, Knot.isOpenEmbedding_shrink_comp hb hr0 hr1, ?_⟩
    rw [← hsP]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, rfl⟩ := hbP hq
    exact ⟨y, rfl⟩
  have hC : ¬ Port.IsUnknotInSphere (Port.tubeCore shr) := fun hU => by
    obtain ⟨h, -, hh⟩ := hU
    have hcore : Port.tubeCore shr = ν '' {p | (p.2 : ℂ) = 0} := by
      rw [Port.tubeCore, range_comp, hshrs, image_comp]
      refine congrArg (ν '' ·) (Subset.antisymm ?_ ?_)
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        simp [s, Port.SolidTorus.core]; rfl
      · rintro p (hp : (p.2 : ℂ) = 0)
        exact ⟨_, ⟨p.1, rfl⟩, Prod.ext rfl (Subtype.ext (by simp [Port.SolidTorus.core, s, hp]))⟩
    rw [hcore] at hh
    refine hC.2 ⟨h.symm, ?_⟩
    rw [← hh, h.symm.image_eq_preimage_symm, h.symm_symm, h.injective.preimage_image]
    rfl
  have hmem : ∀ y : Circle × Circle, shr (Port.SolidTorus.boundaryMap y) ∈ (ν '' P)ᶜ := fun y => by
    rw [← himage]
    rintro ⟨p, hp, hpe⟩
    exact (hP'o hp).ne ((congrArg (fun q : Circle × ℂ => ‖q.2‖) (hf.injective hpe)).trans
      (Circle.norm_coe y.2))
  have hshrc : Continuous fun y : Circle × Circle => shr (Port.SolidTorus.boundaryMap y) :=
    hf.continuous.comp (by unfold Port.SolidTorus.boundaryMap; fun_prop)
  let ι' : C(Circle × Circle, ↥(ν '' P)ᶜ) := ⟨fun y => ⟨_, hmem y⟩, hshrc.subtype_mk hmem⟩
  refine Knot.injective_map_boundaryTorus_of_shrink hν.continuous hν.injective hr0.le hr1.le hPr ι
    ι' hι (fun y => hfν _) x ?_
  have key : ∀ (K : Set Port.SphereThree) (j : C(Port.Torus, ↥Kᶜ)), shr '' P' = K →
      (∀ y, (j y : Port.SphereThree) = shr (Port.SolidTorus.boundaryMap y)) →
      Injective (FundamentalGroup.map j x) := by
    rintro K j rfl hj
    exact Port.injective_map_companionTorus Port.Smoothing.handleStraightens
      ⟨f, hf, fun _ => rfl⟩ hC hP' hP'o hball' j hj x
  exact key _ ι' himage fun _ => rfl

/-- The companion torus of a tube with knotted core is incompressible off a pattern.

Route: Schubert's incompressibility of companion tori, by the loop theorem, is the ported
`Port.injective_map_companionTorus`, with `Port.Smoothing.handleStraightens` for the straightening
of handles; an arbitrary topological tube is first shrunk
(`Knot.exists_isOpenEmbedding_shrink`, `Knot.injective_map_boundaryTorus_of_shrink`). -/
theorem injective_map_tubeBoundary_proved
    (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (τ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hτ : Knot.IsTube C τ) (hC : Knot.IsKnotted C)
    (P : Set (Circle × closedBall (0 : ℂ) 1)) (hP : IsCompact P)
    (hinterior : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1)
    (hball : ¬ ∃ b : EuclideanSpace ℝ (Fin 3) → Circle × closedBall (0 : ℂ) 1,
      IsOpenEmbedding b ∧ P ⊆ range b) :
    ∃ ι : C(Circle × Circle,
        ((τ '' P)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))),
      (∀ (x : Circle × Circle) (p : Circle × closedBall (0 : ℂ) 1),
        p.1 = x.1 → (p.2 : ℂ) = (x.2 : ℂ) →
          (ι x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = τ p) ∧
        ∀ x, Injective (FundamentalGroup.map ι x) := by
  obtain ⟨hτe, rfl, -⟩ := hτ
  let b : Circle × Circle → Circle × closedBall (0 : ℂ) 1 := fun y =>
    (y.1, ⟨(y.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe y.2).le⟩)
  have hmem : ∀ y, τ (b y) ∈ (τ '' P)ᶜ := fun y ⟨p, hp, hpe⟩ =>
    (hinterior p hp).ne (by rw [hτe.injective hpe]; exact Circle.norm_coe y.2)
  have hb : Continuous b := by fun_prop
  exact ⟨⟨fun y => ⟨_, hmem y⟩, (hτe.continuous.comp hb).subtype_mk hmem⟩,
    fun y p h1 h2 => congrArg τ (Prod.ext h1.symm (Subtype.ext h2.symm)),
    fun x => injective_map_companion hτe hC hP hinterior hball _ (fun _ => rfl) x⟩

end Port
