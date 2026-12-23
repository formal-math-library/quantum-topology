import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.InteriorExtension
import Canon.Other.Proofs.Lemmas.Skein.Stacking
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneLoops
import Canon.Other.Proofs.Skein.Stack
import Canon.Other.Proofs.Skein.Stated.ClosedLink
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# The tangle class of a framed link

A framed link in the thickening of a surface with boundary, pushed off the boundary, is a tangle
without arcs. Its class does not depend on the push, is an invariant of isotopy and is
multiplicative for stacking.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

variable (F) in
/-- The inclusion of the thickening in `F × ℝ`. -/
def heightIncl : F × openUnitInterval → F × ℝ := Prod.map id Subtype.val

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma contMDiff_heightIncl :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel ∞ (heightIncl F) :=
  contMDiff_id.prodMap contMDiff_subtype_val

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma heightIncl_injective : Injective (heightIncl F) :=
  injective_id.prodMap Subtype.val_injective

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma mfderiv_heightIncl (x : F × openUnitInterval) :
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by
  rw [heightIncl, mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _), mfderiv_id, mfderiv_opens_val]
  ext v <;> rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma injective_mfderiv_heightIncl (x : F × openUnitInterval) :
    Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) x) := by
  rw [mfderiv_heightIncl]
  exact fun _ _ h => h

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma tangentMap_heightIncl
    (p : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) p =
      ⟨(p.proj.1, (p.proj.2 : ℝ)), p.2⟩ := by
  simp only [tangentMap, mfderiv_heightIncl]
  rfl

namespace Tangle

/-- A link over the interior is a tangle without arcs. -/
theorem exists_isClosedLinkOf_of_interior
    (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval))
    (hL : ∀ i t, (𝓡∂ 2).IsInteriorPoint (L.curve i t).1) :
    ∃ α : Tangle F, α.IsClosedLinkOf L := by
  refine ⟨⟨L.numComponents, 0,
    fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) (L.band i t),
    fun i => i.elim0, ?_⟩, rfl, Equiv.refl _, fun _ _ => rfl⟩
  exact
    { loops := L.isFramedLinkBand.map contMDiff_heightIncl heightIncl_injective
        injective_mfderiv_heightIncl
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun _ i => i.elim0
      loop_height := fun i t => (L.band i t).proj.2.2
      arc_height := fun i => i.elim0
      loop_interior := hL
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }

end Tangle

namespace StatedTangle

/-- Tangles of two links that an isotopy through the interior joins have one class, whatever
their states. -/
lemma class_eq_of_family {L L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {α β : StatedTangle F} (hα : α.toTangle.IsClosedLinkOf L) (hβ : β.toTangle.IsClosedLinkOf L')
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    {Φ : Fin L.numComponents → ℝ × ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hΦ : FramedLink.IsSmoothFamily Φ) (hint : ∀ i p, (𝓡∂ 2).IsInteriorPoint (Φ i p).proj.1)
    (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (h1 : ∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) :
    TangleClass.mk α = TangleClass.mk β := by
  obtain ⟨hα₀, a, ha⟩ := hα
  obtain ⟨hβ₀, b, hb⟩ := hβ
  have elim : ∀ {P : Sort _}, Fin α.numArcs → P := fun i => (Fin.cast hα₀ i).elim0
  let incl := tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
  have hband : ∀ u, IsFramedLinkBand fun i t => incl (Φ (a.symm i) (u, t)) := fun u =>
    have h := (hΦ.2 u).map contMDiff_heightIncl heightIncl_injective injective_mfderiv_heightIncl
    ⟨fun i => h.smooth _, fun i => h.periodic _,
      fun i j s t hst => (h.injective _ _ s t hst).imp_left fun e => a.symm.injective e,
      fun i => h.independent _⟩
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨finCongr (hα₀.trans hβ₀.symm), fun _ => false,
    ⟨a.symm.trans (e.trans b), fun i => r (a.symm i), fun i p => incl (Φ (a.symm i) p),
      fun i p => α.arc i p.2,
      fun i => (contMDiff_heightIncl.contMDiff_tangentMap le_rfl).comp (hΦ.1 _),
      fun i => elim i, fun u =>
        { loops := hband u
          smooth := fun i => elim i
          injective := fun i => elim i
          disjoint := fun _ i => elim i
          loop_height := fun i t => (Φ (a.symm i) (u, t)).proj.2.2
          arc_height := fun i => elim i
          loop_interior := fun i t => hint _ _
          arc_interior := fun i => elim i
          end_boundary := fun i => elim i
          transverse := fun i => elim i
          independent := fun i => elim i
          vertical := fun i => elim i
          heights_ne := fun p => elim p.1 },
      fun i t => ?_, fun i => elim i, fun i t => ?_, fun i => elim i⟩, fun i => elim i⟩)
  · exact (congrArg incl (h0 _ t)).trans ((ha _ t).symm.trans (by rw [Equiv.apply_symm_apply]))
  · exact (congrArg incl (h1 _ t)).trans (hb _ _).symm

/-- Two tangles of one link have one class. -/
lemma class_eq_of_isClosedLinkOf {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {α β : StatedTangle F} (hα : α.toTangle.IsClosedLinkOf L)
    (hβ : β.toTangle.IsClosedLinkOf L) : TangleClass.mk α = TangleClass.mk β := by
  refine class_eq_of_family hα hβ (Equiv.refl _) (fun _ => false)
    (FramedLink.isSmoothFamily_const L) (fun i p => ?_) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨-, a, ha⟩ := hα
  have h := α.isTangleBand.loop_interior (a i) p.2
  rwa [ha] at h

/-- Stacking links is stacking tangles: in both the first factor is above. -/
lemma isClosedLinkOf_stack {α β : StatedTangle F}
    {L K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hα : α.toTangle.IsClosedLinkOf L) (hβ : β.toTangle.IsClosedLinkOf K) :
    (α.stack β).toTangle.IsClosedLinkOf (L.stack K) := by
  obtain ⟨hα₀, a, ha⟩ := hα
  obtain ⟨hβ₀, b, hb⟩ := hβ
  have half : ∀ {g : F × openUnitInterval → F × openUnitInterval} {c : ℝ},
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ g →
      (∀ y, heightIncl F (g y) = ((heightIncl F y).1, 1 / 2 * (heightIncl F y).2 + c)) →
      ∀ p, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F)
          (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) g p) =
        heightMap (1 / 2) c
          (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) p) := fun hg h p => by
    rw [← tangentMap_comp_at p (contMDiff_heightIncl.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)), ← tangentMap_heightChange,
      ← tangentMap_comp_at p ((contMDiff_heightChange _ _).mdifferentiableAt (by simp))
        (contMDiff_heightIncl.mdifferentiableAt (by simp))]
    exact congrArg (fun f => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel f p) (funext h)
  refine ⟨by simp [hα₀, hβ₀],
    finSumFinEquiv.symm.trans ((a.sumCongr b).trans finSumFinEquiv), fun i t => ?_⟩
  have key : ∀ i : Fin (L.numComponents + K.numComponents),
      Fin.append (fun i t => heightMap (1 / 2) (1 / 2) (α.loop i t))
          (fun i t => heightMap (1 / 2) 0 (β.loop i t))
          ((finSumFinEquiv.symm.trans ((a.sumCongr b).trans finSumFinEquiv)) i) t =
        tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) thickeningModel (heightIncl F) (Fin.append
          (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) raise (L.band i t))
          (fun i t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) lower (K.band i t))
          i t) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left, Fin.append_left, ha]
      have h := half (c := 1 / 2) contMDiff_raise (fun y => Prod.ext rfl
        (show (1 + (y.2 : ℝ)) / 2 = 1 / 2 * (y.2 : ℝ) + 1 / 2 by ring))
      exact (h _).symm
    | right i =>
      simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right, Fin.append_right, hb]
      have h := half (c := 0) contMDiff_lower (fun y => Prod.ext rfl
        (show (y.2 : ℝ) / 2 = 1 / 2 * (y.2 : ℝ) + 0 by ring))
      exact (h _).symm
  exact key i

end StatedTangle

variable [T2Space F]

variable (F) in
/-- Every framed link of the thickening has a class of stated tangles: an isotopy invariant,
multiplicative for stacking, that is the class of the link's tangle when it has one. -/
theorem exists_linkTangleClass :
    ∃ c : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval) → TangleClass F,
      (∀ L L', L.IsIsotopic L' → c L = c L') ∧
      (∀ L K, c (L.stack K) = c L * c K) ∧ c (FramedLink.emptyLink _ _) = 1 ∧
      ∀ L (α : StatedTangle F), α.toTangle.IsClosedLinkOf L → c L = TangleClass.mk α := by
  classical
  let f : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval) → TangleClass F := fun L =>
    if h : ∃ α : StatedTangle F, α.toTangle.IsClosedLinkOf L then TangleClass.mk h.choose else 1
  have hf : ∀ L (α : StatedTangle F), α.toTangle.IsClosedLinkOf L → f L = TangleClass.mk α :=
    fun L α h => by
      have h' : ∃ β : StatedTangle F, β.toTangle.IsClosedLinkOf L := ⟨α, h⟩
      simp only [f, dif_pos h']
      exact StatedTangle.class_eq_of_isClosedLinkOf h'.choose_spec h
  have hfst : ∀ x : F × openUnitInterval, ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint x ↔
      (𝓡∂ 2).IsInteriorPoint x.1 := fun x => by
    have hi := ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ)) (M := F)
      (N := openUnitInterval)
    exact ⟨fun h => (hi.subset h).1, fun h => hi.superset ⟨h, BoundarylessManifold.isInteriorPoint⟩⟩
  have htangle : ∀ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      (∀ i t, ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint (L.curve i t)) →
        ∃ α : StatedTangle F, α.toTangle.IsClosedLinkOf L := fun L hL => by
    obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior L fun i t =>
      (hfst _).1 (hL i t)
    exact ⟨⟨α, fun _ => 1⟩, hα⟩
  obtain ⟨c, hc, hcf⟩ := FramedLink.IsInteriorInvariant.exists_extension (f := f)
    fun L L' e r Φ hΦ hint h0 h1 => by
      have hL : ∀ i t, ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint (L.curve i t) := fun i t => by
        simpa only [FramedLink.curve, h0] using hint i (0, t)
      have hL' : ∀ i t, ((𝓡∂ 2).prod 𝓘(ℝ)).IsInteriorPoint (L'.curve i t) := fun j t => by
        obtain ⟨i, rfl⟩ := e.surjective j
        have := hint i (1, if r i then -t else t)
        rw [h1] at this
        cases hr : r i <;> simp_all [FramedLink.curve]
      obtain ⟨α, hα⟩ := htangle L hL
      obtain ⟨β, hβ⟩ := htangle L' hL'
      rw [hf L α hα, hf L' β hβ]
      exact StatedTangle.class_eq_of_family hα hβ e r hΦ (fun i p => (hfst _).1 (hint i p)) h0 h1
  have hcα : ∀ L (α : StatedTangle F), α.toTangle.IsClosedLinkOf L → c L = TangleClass.mk α :=
    fun L α h => by
      refine (hcf L fun i t => ?_).trans (hf L α h)
      obtain ⟨-, a, ha⟩ := h
      have := α.isTangleBand.loop_interior (a i) t
      rw [ha] at this
      exact (hfst _).2 this
  refine ⟨c, hc, fun L K => ?_, hcα _ (.empty F) ⟨rfl, Equiv.refl _, fun i => i.elim0⟩, hcα⟩
  obtain ⟨L', hLL', hL'⟩ := L.exists_isIsotopic_interior
  obtain ⟨K', hKK', hK'⟩ := K.exists_isIsotopic_interior
  obtain ⟨α, hα⟩ := htangle L' hL'
  obtain ⟨β, hβ⟩ := htangle K' hK'
  rw [hc _ _ (hLL'.stack hKK'), hc L L' hLL', hc K K' hKK', hcα _ α hα, hcα _ β hβ,
    hcα _ _ (StatedTangle.isClosedLinkOf_stack hα hβ)]
  exact (TangleClass.mk_mul_mk α β).symm

end Canon.Skein

end
