import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.StrandModified
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.SharedRegion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Modifying triples that differ in a cube all in one box

Triples in one manifold that agree off the cube of a chart and show diagrams there, with an end
of projective colour, are modified by the same coupons in one box on the straight row of that end.
The modified triples again agree off the cube, in graphs and classes, and show the same diagrams
in a shorter column.

## Main results

* `Canon.ColouredTriple.exists_common_modification`
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {T T' : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {U : Set M}

/-- Graphs with the same part of their pictures in a region cover the same points there. -/
lemma image_inter_eq_of_restrict_eq
    (h : (RibbonPicture.ofGraph T).restrict U = (RibbonPicture.ofGraph T').restrict U) :
    T.image ∩ U = T'.image ∩ U :=
  Set.ext fun _ => ⟨fun hy => ⟨mem_image_of_restrict_eq h hy.1 hy.2, hy.2⟩,
    fun hy => ⟨mem_image_of_restrict_eq h.symm hy.1 hy.2, hy.2⟩⟩

/-- Graphs with the same part of their pictures in a region cover the same strands there. -/
lemma strandsAlong_eq_of_restrict_eq {S : Set M} (hS : S ⊆ U)
    (h : (RibbonPicture.ofGraph T).restrict U = (RibbonPicture.ofGraph T').restrict U) :
    T.strandsAlong (𝓡 3) id S = T'.strandsAlong (𝓡 3) id S := by
  rw [strandsAlong_id_eq_ribbons, strandsAlong_id_eq_ribbons]
  refine congrArg (_ '' ·) (Set.ext fun d => ⟨fun ⟨hd, hp⟩ => ⟨?_, hp⟩, fun ⟨hd, hp⟩ => ⟨?_, hp⟩⟩)
  · exact ((congrArg RibbonPicture.ribbons h).subset
      (show d ∈ ((RibbonPicture.ofGraph T).restrict U).ribbons from ⟨hd, hS hp⟩)).1
  · exact ((congrArg RibbonPicture.ribbons h).symm.subset
      (show d ∈ ((RibbonPicture.ofGraph T').restrict U).ribbons from ⟨hd, hS hp⟩)).1

end EmbeddedRibbonGraph

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}

/-- The value of a class that agrees with that of the triple outside a set, on a space mapped
outside. -/
private lemma AgreesOutside.omega_map {G : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier}
    {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {B : Set X.manifold.carrier} (h : X.AgreesOutside G ω' B) {D : Set X.manifold.carrier}
    (hD : Disjoint D (X.graph.image ∪ B)) (a : C(↥D, ↥G.imageᶜ))
    (ha : ∀ p, (a p : X.manifold.carrier) = p) (b : C(↥D, ↥X.graph.imageᶜ))
    (hb : ∀ p, (b p : X.manifold.carrier) = p) (z : singularHomology 1 ↥D) :
    ω' (singularHomologyMap 1 a z) = X.omega (singularHomologyMap 1 b z) := by
  obtain ⟨j, j', hj, hj', hjη⟩ := h
  let k : C(↥D, ↥(X.graph.image ∪ B)ᶜ) :=
    ⟨fun p => ⟨p, disjoint_left.1 hD p.2⟩, continuous_subtype_val.subtype_mk _⟩
  rw [show a = j'.comp k from
      ContinuousMap.ext fun p => Subtype.ext ((ha p).trans (hj' (k p)).symm),
    show b = j.comp k from
      ContinuousMap.ext fun p => Subtype.ext ((hb p).trans (hj (k p)).symm),
    singularHomologyMap_comp, singularHomologyMap_comp]
  exact hjη _

/-- **One box for all.** Compatible triples that agree off the cube of a chart and show diagrams
there, with an end of projective colour, have modifications by the same coupons in one box off a
shorter column, which agree off the cube and show the diagrams in the shorter column. -/
theorem exists_common_modification {n : ℕ} (X : ColouredTriple r)
    {φ : E3 → X.manifold.carrier} (hφ : IsPositiveEmbedding X.manifold.orientation φ)
    (G : Fin (n + 1) → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
    (hG : ∀ i, (G i).numEnds = 0)
    (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hX : ∀ i, IsCompatible ⟨X.manifold, G i, hG i, η i⟩)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d : Fin (n + 1) →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : Fin (n + 1) →
      SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hshow : ∀ i, ShowsInCube φ (G i) (d i) δ x x' (P i))
    (hsame : ∀ i j, (RibbonPicture.ofGraph (G i)).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (G j)).restrict (φ '' closedBox)ᶜ)
    (hclass : ∀ i j,
      AgreesOutside ⟨X.manifold, G i, hG i, η i⟩ (G j) (η j) (φ '' closedBox))
    (hP : ∃ e ∈ s ++ t, Projective e.1) :
    ∃ (φ' : E3 → X.manifold.carrier) (Q W : UnrolledWeightModule r) (α : ℂ)
      (f : CouponColour (UnrolledWeightModule r) [(Q, true)]
        [(highestWeightModule r α, true), (W, true)])
      (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
        [(Q, true)])
      (G' : Fin (n + 1) → EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
      (hG' : ∀ i, (G' i).numEnds = 0)
      (ω' : ∀ i, singularHomology 1 ↥(G' i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (P' : Fin (n + 1) →
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))),
      Disjoint (range φ') (φ '' columnBox (-(1 + δ / 2)) (1 + δ / 2)) ∧
      (∀ i, IsModificationWith ⟨X.manifold, G i, hG i, η i⟩ φ' f g (G' i) (ω' i)) ∧
      (∀ i, IsCompatible ⟨X.manifold, G' i, hG' i, ω' i⟩) ∧
      (∀ i, ShowsInCube φ (G' i) (d i) (δ / 2) x x' (P' i)) ∧
      (∀ i j, (RibbonPicture.ofGraph (G' i)).restrict (φ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph (G' j)).restrict (φ '' closedBox)ᶜ) ∧
      ∀ i j,
        AgreesOutside ⟨X.manifold, G' i, hG' i, ω' i⟩ (G' j) (ω' j) (φ '' closedBox) := by
  set K := φ '' closedBox with hK_def
  set C := φ '' columnBox (-(1 + δ)) (1 + δ)
  set C' := φ '' columnBox (-(1 + δ / 2)) (1 + δ / 2)
  have hKc : IsClosed K := (RibbonTangle.isCompact_closedBox.image hφ.1.continuous).isClosed
  have hKC' : K ⊆ C' := image_mono (closedBox_subset_columnBox (by linarith))
  -- the box
  obtain ⟨p, hp, hproj⟩ := hP
  obtain ⟨z, e, u, hz0, hz1, hz2, hu, hcur, hcol⟩ := (hshow 0).exists_strand_mem_interior
    hφ.1.injective (fun _ _ m _ => (Fin.cast (hG 0) m).elim0) hδ.le hp (a := 1 + 3 * δ / 4) (by
      linarith) (by linarith)
  set Wz : Set E3 := {w | |w 0| < 1 ∧ 1 + δ / 2 < |w 1| ∧ |w 1| < 1 + δ ∧ |w 2| < 1}
  have habs : ∀ k : Fin 3, Continuous fun w : E3 => |w k| := fun k => by fun_prop
  have hWo : IsOpen Wz := (isOpen_lt (habs 0) continuous_const).inter
    ((isOpen_lt continuous_const (habs 1)).inter ((isOpen_lt (habs 1) continuous_const).inter
      (isOpen_lt (habs 2) continuous_const)))
  have hzW : φ z ∈ φ '' Wz := mem_image_of_mem φ
    ⟨hz0, by rw [hz1]; linarith, by rw [hz1]; linarith, by rw [hz2]; norm_num⟩
  obtain ⟨φ', hbox₀, hrange, -, -⟩ := exists_isModificationBox
    (X := ⟨X.manifold, G 0, hG 0, η 0⟩) (e := e) (t := u) (hcol ▸ hproj) hu
    (U := φ '' Wz) ((hφ.1.isOpenMap _ hWo).mem_nhds (hcur ▸ hzW))
  set Q := (G 0).strandColour e
  have hB : φ' '' modificationBox ⊆ φ '' Wz := (image_subset_range _ _).trans hrange
  have hWC : φ '' Wz ⊆ C := image_mono fun w hw =>
    ⟨hw.1.le, hw.2.2.2.le, abs_le.1 hw.2.2.1.le⟩
  have hWC' : Disjoint (φ '' Wz) C' := by
    refine (disjoint_image_iff hφ.1.injective).2 (disjoint_left.2 fun w hw hw' => ?_)
    linarith [abs_le.2 hw'.2.2, hw.2.1]
  have hWK : Disjoint (φ '' Wz) K := hWC'.mono_right hKC'
  have hbox : ∀ i, IsModificationBox ⟨X.manifold, G i, hG i, η i⟩ Q φ' := fun i =>
    { projective := hbox₀.projective
      isLocalDiffeomorphAt := hbox₀.isLocalDiffeomorphAt
      injective := hbox₀.injective
      isOrientationPreserving := hbox₀.isOrientationPreserving
      disjoint_coupon := fun c => by
        rcases (hshow i).coupon_side hφ.1.injective c with h | h
        · exact h.mono_right (hB.trans hWC)
        · exact hWK.symm.mono h hB
      strandsAlong_eq := (EmbeddedRibbonGraph.strandsAlong_eq_of_restrict_eq
        (fun y hy hy' => disjoint_left.1 hWK (hB hy) hy') (hsame i 0)).trans
          hbox₀.strandsAlong_eq }
  -- one choice of coupons
  have := hbox₀.projective
  obtain ⟨W, f, g, hfg, hW⟩ := exists_modificationCoupons (1 / 2 : ℂ) Q
  have hα : ∀ m : ℤ, (1 / 2 : ℂ) ≠ m := fun m hm => by
    have h2 : ((2 * m : ℤ) : ℂ) = (1 : ℤ) := by push_cast; linear_combination -2 * hm
    have := Int.cast_inj.1 h2
    omega
  choose G' ω' hmod using fun i =>
    (hbox i).exists_isModificationWith_of_weightDegree (hX i) f g hα hfg hW
  choose hG' hcomp using fun i => (hmod i).isCompatible
  -- the new pictures
  have hcoupons : ∀ i, (RibbonPicture.ofGraph (G' i)).coupons =
      (RibbonPicture.ofGraph (G i)).coupons ∪
        Prod.swap '' ((fun q => (q.1, φ' ∘ q.2)) '' (modificationDiagram f g).drawnCoupons) :=
    fun i => by
      have h := (hmod i).couponsAlong_eq
      simp only [EmbeddedRibbonGraph.couponsAlong_id_eq_coupons] at h
      refine (Set.image_eq_image Prod.swap_injective).1 (h.trans ?_)
      simp only [image_union, image_image, Prod.swap_swap]
  have hnew : ∀ q ∈ (modificationDiagram f g).drawnCoupons, ∀ v, φ' (q.2 v) ∈ φ '' Wz :=
    fun q hq v => hrange (mem_range_self _)
  have hcompl : ∀ i (S : Set X.manifold.carrier), S ⊆ (φ' '' modificationBox)ᶜ →
      ((RibbonPicture.ofGraph (G' i)).restrict S).ribbons =
        ((RibbonPicture.ofGraph (G i)).restrict S).ribbons := fun i S hS =>
    EmbeddedRibbonGraph.ribbons_restrict_eq_of_strandsAlong_eq
      (EmbeddedRibbonGraph.strandsAlong_eq_of_subset (hmod i).strandsAlong_compl hS)
  have hcolumn : ∀ i, (RibbonPicture.ofGraph (G' i)).restrict C' =
      (RibbonPicture.ofGraph (G i)).restrict C' := fun i =>
    Prod.ext (hcompl i C' fun y hy hy' => disjoint_left.1 hWC' (hB hy') hy) <| Set.ext fun c =>
      ⟨fun ⟨hc, v, hv⟩ => ⟨((hcoupons i).subset hc).resolve_right fun h => by
          obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact disjoint_left.1 hWC' (hnew q hq v) hv, v, hv⟩,
        fun ⟨hc, v, hv⟩ => ⟨(hcoupons i).symm.subset (.inl hc), v, hv⟩⟩
  have hsame' : ∀ i j, (RibbonPicture.ofGraph (G' i)).restrict Kᶜ =
      (RibbonPicture.ofGraph (G' j)).restrict Kᶜ := fun i j => by
    suffices key : ∀ i j, ((RibbonPicture.ofGraph (G' i)).restrict Kᶜ).ribbons ⊆
        ((RibbonPicture.ofGraph (G' j)).restrict Kᶜ).ribbons ∧
        ((RibbonPicture.ofGraph (G' i)).restrict Kᶜ).coupons ⊆
          ((RibbonPicture.ofGraph (G' j)).restrict Kᶜ).coupons from
      Prod.ext ((key i j).1.antisymm (key j i).1) ((key i j).2.antisymm (key j i).2)
    intro i j
    refine ⟨fun y ⟨hy, hyK⟩ => ⟨?_, hyK⟩, fun c ⟨hc, v, hv⟩ => ⟨?_, v, hv⟩⟩
    · by_cases hyB : y.framed.proj ∈ φ' '' modificationBox
      · exact ((EmbeddedRibbonGraph.ribbons_restrict_eq_of_strandsAlong_eq
          ((hmod i).strandsAlong_box.trans (hmod j).strandsAlong_box.symm)).subset ⟨hy, hyB⟩).1
      · have h₁ := ((hcompl i _ subset_rfl).subset ⟨hy, hyB⟩).1
        have h₂ := ((congrArg RibbonPicture.ribbons (hsame i j)).subset
          (show y ∈ ((RibbonPicture.ofGraph (G i)).restrict Kᶜ).ribbons from ⟨h₁, hyK⟩)).1
        exact ((hcompl j _ subset_rfl).symm.subset ⟨h₂, hyB⟩).1
    · rcases (hcoupons i).subset hc with hc | hc
      · exact (hcoupons j).symm.subset (.inl ((congrArg RibbonPicture.coupons (hsame i j)).subset
          (show c ∈ ((RibbonPicture.ofGraph (G i)).restrict Kᶜ).coupons from ⟨hc, v, hv⟩)).1)
      · exact (hcoupons j).symm.subset (.inr hc)
  -- the new classes
  have himg : ∀ i j, (G i).image ∪ K = (G j).image ∪ K := fun i j => by
    have h := EmbeddedRibbonGraph.image_inter_eq_of_restrict_eq (hsame i j)
    rw [← Set.sdiff_eq, ← Set.sdiff_eq] at h
    rw [← sdiff_union_self, h, sdiff_union_self]
  have himg' : ∀ i j, (G' i).image ∪ K = (G' j).image ∪ K := fun i j => by
    have h := EmbeddedRibbonGraph.image_inter_eq_of_restrict_eq (hsame' i j)
    rw [← Set.sdiff_eq, ← Set.sdiff_eq] at h
    rw [← sdiff_union_self, h, sdiff_union_self]
  have hagree : ∀ i j,
      AgreesOutside ⟨X.manifold, G' i, hG' i, ω' i⟩ (G' j) (ω' j) K := fun i j => by
    let a : C(↥((G' i).image ∪ K)ᶜ, ↥(G' i).imageᶜ) :=
      ⟨fun q => ⟨q, fun h => q.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
    let b : C(↥((G' i).image ∪ K)ᶜ, ↥(G' j).imageᶜ) :=
      ⟨fun q => ⟨q, fun h => q.2 ((himg' i j).symm.subset (.inl h))⟩,
        continuous_subtype_val.subtype_mk _⟩
    refine ⟨a, b, fun _ => rfl, fun _ => rfl, ?_⟩
    refine DFunLike.congr_fun (f := (ω' j).comp (singularHomologyMap 1 b))
      (g := (ω' i).comp (singularHomologyMap 1 a)) ((hmod i).hom_ext hKc
        (hWK.symm.mono_right hB) (fun k hk w => ?_) fun γ hγ => ?_)
    · set D := ((G i).image ∪ φ' '' modificationBox ∪ K)ᶜ
      have hDi : Disjoint D ((G i).image ∪ φ' '' modificationBox) :=
        disjoint_left.2 fun y hy h => hy (.inl h)
      have hDK : Disjoint D ((G i).image ∪ K) :=
        disjoint_left.2 fun y hy h => hy (h.imp_left .inl)
      have hDj : Disjoint D ((G j).image ∪ φ' '' modificationBox) :=
        disjoint_left.2 fun y hy h => h.elim
          (fun h => disjoint_left.1 hDK hy ((himg i j).symm.subset (.inl h)))
          fun h => hy (.inl (.inr h))
      let a₀ : C(↥D, ↥(G i).imageᶜ) :=
        ⟨fun q => ⟨q, fun h => disjoint_left.1 hDi q.2 (.inl h)⟩,
          continuous_subtype_val.subtype_mk _⟩
      let b₀ : C(↥D, ↥(G j).imageᶜ) :=
        ⟨fun q => ⟨q, fun h => disjoint_left.1 hDj q.2 (.inl h)⟩,
          continuous_subtype_val.subtype_mk _⟩
      simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
      rw [(hmod j).agreesOutside.omega_map hDj _ (fun q => hk q) b₀ (fun _ => rfl),
        (hmod i).agreesOutside.omega_map hDi _ (fun q => hk q) a₀ (fun _ => rfl)]
      exact (hclass i j).omega_map hDK b₀ (fun _ => rfl) a₀ (fun _ => rfl) _
    · simp only [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
      rw [(hmod i).omega_shortLoop (γ := a.comp γ) hγ, (hmod j).omega_shortLoop (γ := b.comp γ) hγ]
  exact ⟨φ', Q, W, _, f, g, G', hG', ω',
    fun i => (P i).restrict (columnBox (-(1 + δ / 2)) (1 + δ / 2)),
    hWC'.mono_left hrange, hmod, hcomp,
    fun i => (hshow i).mono hφ.1.injective (by linarith) (by linarith) (hcolumn i),
    hsame', hagree⟩

end ColouredTriple

end Canon

end
