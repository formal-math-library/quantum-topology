import Canon.Other.Proofs.Lemmas.TQFT.Surface.SmoothPiece

/-!
# Gluing pieces of a manifold

Two pieces meeting along a common zero section, on which their collars fit, glue to their union.

## Main definitions

* `SmoothPiece.seamMap P Q`: the seam of two pieces.

## Main results

* `SmoothPiece.exists_diffeomorph_comp`, `SmoothPiece.isEquivalent_comp`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SmoothPiece

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M] {A B C : ClosedManifold d}

/-- The seam of two pieces: negative numbers run into the outgoing collar of the first, positive
ones into the incoming collar of the second. -/
def seamMap {A B C : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) C] (P : SmoothPiece (d := d) M A B)
    (Q : SmoothPiece (d := d) M B C) (p : B × ℝ) : M :=
  if p.2 ≤ 0 then P.outMap (p.1, Manifold.halfLineMk (-p.2))
  else Q.inMap (p.1, Manifold.halfLineMk p.2)

variable [T2Space M] {P : SmoothPiece (d := d) M A.carrier B.carrier}
  {Q : SmoothPiece (d := d) M B.carrier C.carrier} {R : SmoothPiece (d := d) M A.carrier C.carrier}

/-- Two pieces that meet only in a common zero section, along which their collars make a local
diffeomorphism, glue to the piece that is their union. -/
theorem exists_diffeomorph_comp
    (hcarrier : R.carrier = P.carrier ∪ Q.carrier)
    (hinter : P.carrier ∩ Q.carrier ⊆ P.outMap '' {p | p.2 = 0})
    (hzero : ∀ y, P.outMap (y, 0) = Q.inMap (y, 0))
    (hseam : ∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ (seamMap P Q) (y, 0))
    (hin : ∀ x, P.inMap =ᶠ[𝓝 (x, 0)] R.inMap)
    (hout : ∀ z, Q.outMap =ᶠ[𝓝 (z, 0)] R.outMap) :
    ∃ Φ : (P.toUnorientedBordism.comp Q.toUnorientedBordism).carrier
        ≃ₘ^∞⟮collarModel d, collarModel d⟯ R.Space,
      (∀ q, R.val (Φ ((P.toUnorientedBordism.gluing Q.toUnorientedBordism).inl q)) = P.val q) ∧
      (∀ q, R.val (Φ ((P.toUnorientedBordism.gluing Q.toUnorientedBordism).inr q)) = Q.val q) ∧
      (∀ x, Φ ∘ (P.toUnorientedBordism.comp Q.toUnorientedBordism).inCollar
        =ᶠ[𝓝 (x, 0)] R.inIncl) ∧
      ∀ z, Φ ∘ (P.toUnorientedBordism.comp Q.toUnorientedBordism).outCollar
        =ᶠ[𝓝 (z, 0)] R.outIncl := by
  set G := P.toUnorientedBordism.gluing Q.toUnorientedBordism with hG
  have hP : ∀ q : P.Space, P.val q ∈ R.carrier := fun q ↦ hcarrier ▸ .inl (P.val_mem q)
  have hQ : ∀ q : Q.Space, Q.val q ∈ R.carrier := fun q ↦ hcarrier ▸ .inr (Q.val_mem q)
  let f₁ : P.Space → R.Space := fun q ↦ ⟨P.val q, hP q⟩
  let f₂ : Q.Space → R.Space := fun q ↦ ⟨Q.val q, hQ q⟩
  have hc₁ : Continuous f₁ := P.continuous_val.subtype_mk _
  have hc₂ : Continuous f₂ := Q.continuous_val.subtype_mk _
  let Φ : G.Space → R.Space := G.desc f₁ f₂ fun y ↦ R.val_injective (hzero y)
  have hΦc : Continuous Φ := G.continuous_desc hc₁ hc₂
  -- the inner points of the two pieces, and the middle, are inner points of the union
  have innP : ∀ w ∈ P.inner, w ∈ R.inner := by
    intro w hw
    refine ⟨hcarrier ▸ .inl hw.1, ?_⟩
    rintro (⟨⟨x, t⟩, (rfl : t = 0), hx⟩ | ⟨⟨z, t⟩, (rfl : t = 0), hz⟩)
    · exact P.inMap_notMem_inner_iff.2 rfl ((hin x).self_of_nhds.trans hx ▸ hw)
    · have hz' : Q.outMap (z, 0) = w := (hout z).self_of_nhds.trans hz
      exact hw.2 (.inr (hinter ⟨hw.1, hz' ▸ Q.outMap_mem _⟩))
  have innQ : ∀ w ∈ Q.inner, w ∈ R.inner := by
    intro w hw
    refine ⟨hcarrier ▸ .inr hw.1, ?_⟩
    rintro (⟨⟨x, t⟩, (rfl : t = 0), hx⟩ | ⟨⟨z, t⟩, (rfl : t = 0), hz⟩)
    · have hx' : P.inMap (x, 0) = w := (hin x).self_of_nhds.trans hx
      obtain ⟨⟨y, t⟩, (rfl : t = 0), hy⟩ := hinter ⟨hx' ▸ P.inMap_mem _, hw.1⟩
      exact Q.inMap_notMem_inner_iff.2 rfl ((hzero y).symm.trans hy ▸ hw)
    · exact Q.outMap_notMem_inner_iff.2 rfl ((hout z).self_of_nhds.trans hz ▸ hw)
  have innMid : ∀ y, P.outMap (y, 0) ∈ R.inner := by
    intro y
    refine ⟨hcarrier ▸ .inl (P.outMap_mem _), ?_⟩
    rintro (⟨⟨x, t⟩, (rfl : t = 0), hx⟩ | ⟨⟨z, t⟩, (rfl : t = 0), hz⟩)
    · exact disjoint_left.1 P.disjoint_maps ⟨(x, 0), (hin x).self_of_nhds.trans hx⟩ ⟨(y, 0), rfl⟩
    · exact disjoint_left.1 Q.disjoint_maps ⟨(y, 0), (hzero y).symm⟩
        ⟨(z, 0), (hout z).self_of_nhds.trans hz⟩
  -- the comparison map is a local diffeomorphism
  have h₁ : ∀ q ∈ G.away₁, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ (Φ ∘ G.inl) q :=
      by
    intro q hq
    by_cases hi : P.val q ∈ P.inner
    · exact (R.isLocalDiffeomorphAt_val (q := f₁ q) (innP _ hi)).of_comp hc₁.continuousAt
        (P.isLocalDiffeomorphAt_val hi)
    obtain ⟨(w | ⟨x, t⟩) | ⟨y, t⟩, rfl⟩ := P.surjective_cover q
    · exact absurd w.2 hi
    · obtain rfl : t = 0 := P.inMap_notMem_inner_iff.1 hi
      exact (P.isLocalDiffeomorph_inIncl _).of_comp_right
        ((R.isLocalDiffeomorph_inIncl _).congr_of_eventuallyEq
          ((hin x).mono fun p hp ↦ R.val_injective hp))
    · obtain rfl : t = 0 := P.outMap_notMem_inner_iff.1 hi
      exact absurd ⟨y, rfl⟩ hq
  have h₂ : ∀ q ∈ G.away₂, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ (Φ ∘ G.inr) q :=
      by
    intro q hq
    by_cases hi : Q.val q ∈ Q.inner
    · exact (R.isLocalDiffeomorphAt_val (q := f₂ q) (innQ _ hi)).of_comp hc₂.continuousAt
        (Q.isLocalDiffeomorphAt_val hi)
    obtain ⟨(w | ⟨y, t⟩) | ⟨z, t⟩, rfl⟩ := Q.surjective_cover q
    · exact absurd w.2 hi
    · obtain rfl : t = 0 := Q.inMap_notMem_inner_iff.1 hi
      exact absurd ⟨y, rfl⟩ hq
    · obtain rfl : t = 0 := Q.outMap_notMem_inner_iff.1 hi
      exact (Q.isLocalDiffeomorph_outIncl _).of_comp_right
        ((R.isLocalDiffeomorph_outIncl _).congr_of_eventuallyEq
          ((hout z).mono fun p hp ↦ R.val_injective hp))
  have hcomp : R.val ∘ (Φ ∘ G.seam) = seamMap P Q := by
    funext p
    rcases le_or_gt p.2 0 with hp | hp
    · simp only [comp_apply, seamMap, if_pos hp, G.seam_of_nonpos hp]
      rfl
    · simp only [comp_apply, seamMap, if_neg hp.not_ge, G.seam_of_nonneg hp.le]
      rfl
  have h₃ : ∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ (Φ ∘ G.seam) (y, 0) := by
    intro y
    refine IsLocalDiffeomorphAt.of_comp (f := R.val) (R.isLocalDiffeomorphAt_val ?_)
      (hΦc.comp G.continuous_seam).continuousAt (hcomp ▸ hseam y)
    have : R.val (Φ (G.seam (y, 0))) = P.outMap (y, 0) := by
      refine (congrFun hcomp (y, 0)).trans ?_
      simp [seamMap, Manifold.halfLineMk_of_nonpos]
    show R.val (Φ (G.seam (y, 0))) ∈ R.inner
    rw [this]
    exact innMid y
  have hΦ : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ Φ := fun z ↦ by
    rcases G.exists_away_or_zero z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).of_comp_right (h₁ w hw)
    · exact (G.isLocalDiffeomorphAt_inr hw).of_comp_right (h₂ w hw)
    · exact (G.isLocalDiffeomorph_seam (y, 0)).of_comp_right (h₃ y)
  have hb : Bijective Φ := by
    refine ⟨fun u v huv ↦ ?_, fun r ↦ ?_⟩
    · have key : ∀ (a : P.Space) (b : Q.Space), P.val a = Q.val b → G.inl a = G.inr b := by
        intro a b hab
        obtain ⟨⟨y, t⟩, (rfl : t = 0), hy⟩ := hinter ⟨P.val_mem a, hab ▸ Q.val_mem b⟩
        exact G.inl_eq_inr_iff.2 ⟨y, P.val_injective hy.symm,
          Q.val_injective (hab.symm.trans (hy.symm.trans (hzero y)))⟩
      rcases G.exists_inl_or_inr u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases G.exists_inl_or_inr v with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact congrArg G.inl (P.val_injective (congrArg R.val huv))
      · exact key a b (congrArg R.val huv)
      · exact (key b a (congrArg R.val huv).symm).symm
      · exact congrArg G.inr (Q.val_injective (congrArg R.val huv))
    · have hr := R.val_mem r
      rw [hcarrier] at hr
      rcases hr with hr | hr
      · exact ⟨G.inl ⟨R.val r, hr⟩, R.val_injective rfl⟩
      · exact ⟨G.inr ⟨R.val r, hr⟩, R.val_injective rfl⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal Φ hΦ hb, fun _ ↦ rfl, fun _ ↦ rfl,
    fun x ↦ (hin x).mono fun p hp ↦ R.val_injective hp,
    fun z ↦ (hout z).mono fun p hp ↦ R.val_injective hp⟩

/-- The bordism of such a union is the composite of those of the two pieces. -/
theorem isEquivalent_comp
    (hcarrier : R.carrier = P.carrier ∪ Q.carrier)
    (hinter : P.carrier ∩ Q.carrier ⊆ P.outMap '' {p | p.2 = 0})
    (hzero : ∀ y, P.outMap (y, 0) = Q.inMap (y, 0))
    (hseam : ∀ y, IsLocalDiffeomorphAt ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ (seamMap P Q) (y, 0))
    (hin : ∀ x, P.inMap =ᶠ[𝓝 (x, 0)] R.inMap)
    (hout : ∀ z, Q.outMap =ᶠ[𝓝 (z, 0)] R.outMap) :
    UnorientedBordism.IsEquivalent (P.toUnorientedBordism.comp Q.toUnorientedBordism)
      R.toUnorientedBordism :=
  let ⟨Φ, _, _, h⟩ := exists_diffeomorph_comp hcarrier hinter hzero hseam hin hout
  ⟨Φ, h⟩

end Canon.SmoothPiece
