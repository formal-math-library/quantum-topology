import Canon.Published3.Hyperbolic.CuspNeighbourhood
import Canon.Hyperbolic.CompactCore.Sanity
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Links3.Hyperbolic.CuspModelHoroball

/-!
# Tests for the horoball neighbourhoods of a cusp

* A point above the horizontal plane at height one belongs to the neighbourhood of height `T ≥ 1`
  exactly when it lies above the plane at height `T`.
* The neighbourhoods are open and not empty, they shrink as the height grows, and no point belongs
  to all of them. The closure of the neighbourhood of height `T ≥ 1` is a cusp neighbourhood in the
  sense of `Hyperbolic.CompleteStructure.IsCuspNeighbourhood`, the image of the closed horoball.
* The neighbourhood of height `T ≥ 1` is homeomorphic to the product of a torus and an open ray.
* For a system of disjoint horoball neighbourhoods of all the cusps, the neighbourhoods of height
  one are those of `Hyperbolic.CompleteStructure.horoballNeighbourhood`.
* In the quotient of hyperbolic 3-space by the translations of a lattice, with the coordinate scaled
  by `a`, the neighbourhood of height `T` consists of the points above the height `a * T`.
-/

namespace Published3.Hyperbolic.CuspNeighbourhoodSanity

open _root_.Hyperbolic _root_.Hyperbolic.CuspSanity UpperHalfSpace Matrix

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  {g : SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsCuspHoroball g)

/-- A point at height at least one in the coordinate of the cusp belongs to the neighbourhood of
height `T ≥ 1` exactly when its height is greater than `T`. -/
theorem proj_smul_mem_iff {T : ℝ} (hT : 1 ≤ T) {p : UpperHalfSpace} (hp : 1 ≤ p.t) :
    S.proj (g • p) ∈ cuspNeighbourhood S hg T ↔ T < p.t := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hqp⟩
    obtain ⟨-, -, w₁, w₂, -, -, -, -, -, h⟩ := exists_lattice_of_isCuspHoroball S hg
    obtain ⟨-, -, -, ht⟩ := (h q p (hT.trans (le_of_lt hq)) hp).1 hqp
    rw [ht]
    exact hq
  · exact fun h => ⟨_, ⟨p, h, rfl⟩, rfl⟩

/-- The neighbourhoods of a cusp are open. -/
theorem isOpen_cuspNeighbourhood (T : ℝ) : IsOpen (cuspNeighbourhood S hg T) := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  exact S.proj_isOpenMap _ ((Homeomorph.smul g).isOpenMap _ (isOpen_lt continuous_const ht))

/-- The neighbourhoods of a cusp are not empty. -/
theorem nonempty_cuspNeighbourhood (T : ℝ) : (cuspNeighbourhood S hg T).Nonempty :=
  ⟨_, _, ⟨UpperHalfSpace.mk 0 (|T| + 1) (by positivity), by
    change T < |T| + 1
    linarith [le_abs_self T], rfl⟩, rfl⟩

/-- The neighbourhoods of a cusp shrink as the height grows. -/
theorem antitone_cuspNeighbourhood : Antitone (cuspNeighbourhood S hg) := by
  rintro T T' h _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨_, ⟨p, lt_of_le_of_lt h hp, rfl⟩, rfl⟩

/-- No point of the manifold belongs to all neighbourhoods of a cusp. -/
theorem iInter_cuspNeighbourhood : ⋂ T, cuspNeighbourhood S hg T = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := Set.mem_iInter.1 hx 1
  have h : S.proj (g • p) ∈ cuspNeighbourhood S hg p.t := Set.mem_iInter.1 hx _
  exact lt_irrefl _ ((proj_smul_mem_iff S hg (le_of_lt hp) (le_of_lt hp)).1 h)

/-- The neighbourhood of height one is the image of the open horoball that covers the cusp. -/
theorem cuspNeighbourhood_one : cuspNeighbourhood S hg 1 = S.proj '' horoball g := rfl

/-- For a system of disjoint horoball neighbourhoods of all the cusps, the neighbourhoods of height
one are those of the system. -/
theorem horoballNeighbourhood_eq {k : ℕ} {B : S.CuspBasis k}
    {h : Fin k → SpecialLinearGroup (Fin 2) ℂ} (hB : B.IsHoroballSystem h) (i : Fin k) :
    S.horoballNeighbourhood hB i = cuspNeighbourhood S (hB.isCuspHoroball i) 1 := rfl

include hg in
/-- A cusp is the product of a torus and a ray, with the height as last coordinate: there is a
closed embedding of `S¹ × S¹ × [1, ∞)` into the manifold such that, for every set `s` of heights at
least one, the points with last coordinate in `s` are mapped onto the image of the points with
height in `s` in the coordinate of the cusp. -/
theorem exists_isClosedEmbedding :
    ∃ G : Circle × Circle × Set.Ici (1 : ℝ) → X, Topology.IsClosedEmbedding G ∧
      ∀ s ⊆ Set.Ici (1 : ℝ), S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t ∈ s}) =
        G '' {x | (x.2.2 : ℝ) ∈ s} := by
  have := S.t2Space
  obtain ⟨γ₁, γ₂, w₁, w₂, hγ₁, hγ₂, h₁, h₂, hli, h⟩ := exists_lattice_of_isCuspHoroball S hg
  obtain ⟨G, hG, hrange, hform⟩ := CompleteStructure.exists_isClosedEmbedding_torus_prod_Ici
    hγ₁ hγ₂ h₁ h₂ hli fun p q hp hq hpq => (h p q hp hq).1 hpq
  have key : ∀ (x : Circle × Circle × Set.Ici (1 : ℝ)) (p : UpperHalfSpace), 1 ≤ p.t →
      S.proj (g • p) = G x → p.t = x.2.2 := by
    rintro ⟨u, v, t⟩ p hp hx
    obtain ⟨a, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective u
    obtain ⟨b, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective v
    rw [hform] at hx
    obtain ⟨-, -, -, ht⟩ := (h p (UpperHalfSpace.mk _ _ _) hp t.2).1 hx
    exact ht.symm
  refine ⟨G, hG, fun s hs => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ : S.proj (g • p) ∈ Set.range G := hrange ▸ ⟨_, ⟨p, hs hp, rfl⟩, rfl⟩
    exact ⟨x, (key x p (hs hp) hx.symm ▸ hp : (x.2.2 : ℝ) ∈ s), hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ : G x ∈ S.proj '' ((fun p : UpperHalfSpace => g • p) ''
      {p | 1 ≤ p.t}) := hrange ▸ ⟨x, rfl⟩
    exact ⟨_, ⟨p, ((key x p hp hpx).symm ▸ hx : p.t ∈ s), rfl⟩, hpx⟩

/-- The neighbourhood of height `T ≥ 1` of a cusp, together with its boundary torus, is the image of
the closed horoball of height `T`. -/
theorem closure_cuspNeighbourhood {T : ℝ} (hT : 1 ≤ T) :
    closure (cuspNeighbourhood S hg T) =
      S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | T ≤ p.t}) := by
  obtain ⟨G, hG, h⟩ := exists_isClosedEmbedding S hg
  refine Set.Subset.antisymm (closure_minimal ?_ ?_) ?_
  · exact Set.image_mono (Set.image_mono fun p (hp : T < p.t) => hp.le)
  · refine (h (Set.Ici T) (Set.Ici_subset_Ici.2 hT)).symm ▸ hG.isClosedMap _ ?_
    exact isClosed_Ici.preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  · have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
    have ho : IsOpenMap fun p : UpperHalfSpace => p.t :=
      isOpenMap_snd.comp isOpenEmbedding_coords.isOpenMap
    have hcl : closure {p : UpperHalfSpace | T < p.t} = {p | T ≤ p.t} := by
      have h := ho.preimage_closure_eq_closure_preimage ht (Set.Ioi T)
      rw [closure_Ioi] at h
      exact h.symm
    rw [← hcl]
    exact (Set.image_mono (image_closure_subset_closure_image (continuous_const_smul g))).trans
      (image_closure_subset_closure_image S.proj_continuous)

/-- The neighbourhood of height `T ≥ 1` of a cusp is homeomorphic to the product of a torus and an
open ray. -/
theorem nonempty_homeomorph {T : ℝ} (hT : 1 ≤ T) :
    Nonempty (cuspNeighbourhood S hg T ≃ₜ Circle × Circle × Set.Ioi T) := by
  obtain ⟨G, hG, h⟩ := exists_isClosedEmbedding S hg
  have hs : Set.Ioi T ⊆ Set.Ici 1 := fun t ht => hT.trans (le_of_lt ht)
  have hi : Topology.IsEmbedding (Prod.map id (Prod.map id (Set.inclusion hs)) :
      Circle × Circle × Set.Ioi T → Circle × Circle × Set.Ici (1 : ℝ)) :=
    .prodMap .id (.prodMap .id (.inclusion hs))
  have hr : Set.range (G ∘ Prod.map id (Prod.map id (Set.inclusion hs))) =
      cuspNeighbourhood S hg T := by
    refine (Set.range_comp _ _).trans (Eq.trans ?_ (h (Set.Ioi T) hs).symm)
    congr 1
    ext ⟨u, v, t⟩
    constructor
    · rintro ⟨⟨u', v', t'⟩, hx⟩
      rw [← hx]
      exact t'.2
    · exact fun ht => ⟨(u, v, ⟨t, ht⟩), rfl⟩
  exact ⟨((hG.isEmbedding.comp hi).toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

include hg in
/-- If the closed horoball of height one in the coordinate `g` covers a rank two cusp, then so does
the closed horoball of height `T ≥ 1`, the one of height one in the coordinate scaled by `T`. -/
theorem isCuspHoroball_mul_dilationMatrix {T : ℝ} (hT : 1 ≤ T) :
    S.IsCuspHoroball (g * dilationMatrix T (one_pos.trans_le hT)) := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
  have hsub : (fun p : UpperHalfSpace => g • p) '' {p | T ≤ p.t} ⊆ closedHoroball g :=
    Set.image_mono fun p (hp : T ≤ p.t) => hT.trans hp
  have himg : ∀ γ ∈ Subgroup.closure {γ₁, γ₂},
      γ '' ((fun p : UpperHalfSpace => g • p) '' {p | T ≤ p.t}) =
        (fun p : UpperHalfSpace => g • p) '' {p | T ≤ p.t} := fun γ hγ =>
    image_smul_setOf_t_mem_of_mem_closure h₁ h₂ hγ (Set.Ici T)
  refine ⟨fun γ hγ => ?_, γ₁, γ₂, w₁ / T, w₂ / T, apply_mul_dilationMatrix_smul h₁ T _,
    apply_mul_dilationMatrix_smul h₂ T _, linearIndependent_pair_div hli (one_pos.trans_le hT).ne',
    fun γ => ?_⟩
  · rw [closedHoroball_mul_dilationMatrix]
    exact (hinv γ hγ).imp (fun h => himg γ ((hstab γ).1 ⟨hγ, h⟩))
      fun h => h.mono (Set.image_mono hsub) hsub
  · rw [closedHoroball_mul_dilationMatrix]
    refine ⟨fun h => (hstab γ).1 ⟨h.1, (hinv γ h.1).resolve_right fun hd => ?_⟩,
      fun h => ⟨((hstab γ).2 h).1, himg γ h⟩⟩
    have hne : g • UpperHalfSpace.mk 0 T (one_pos.trans_le hT) ∈
        (fun p : UpperHalfSpace => g • p) '' {p | T ≤ p.t} := ⟨_, le_refl T, rfl⟩
    exact Set.disjoint_left.1 (hd.mono (Set.image_mono hsub) hsub) (h.2.symm ▸ hne) hne

/-- The closure of the neighbourhood of height `T ≥ 1` is a cusp neighbourhood in the sense of
`Hyperbolic.CompleteStructure.IsCuspNeighbourhood`. -/
theorem isCuspNeighbourhood_closure {T : ℝ} (hT : 1 ≤ T) :
    S.IsCuspNeighbourhood (closure (cuspNeighbourhood S hg T)) :=
  ⟨_, isCuspHoroball_mul_dilationMatrix S hg hT, by
    rw [closure_cuspNeighbourhood S hg hT, closedHoroball_mul_dilationMatrix]⟩

/-- In a coordinate scaled by `T` the heights are divided by `T`. -/
theorem cuspNeighbourhood_mul_dilationMatrix {T : ℝ} (hT : 1 ≤ T) (U : ℝ) :
    cuspNeighbourhood S (isCuspHoroball_mul_dilationMatrix S hg hT) U =
      cuspNeighbourhood S hg (T * U) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have h : (fun p : UpperHalfSpace => (g * dilationMatrix T hT0) • p) '' {p | U < p.t} =
      (fun p : UpperHalfSpace => g • p) '' {p | T * U < p.t} := by
    rw [← image_dilationMatrix_smul_setOf_lt T hT0 U, Set.image_image]
    exact Set.image_congr fun p _ => mul_smul g _ p
  exact congrArg (S.proj '' ·) h

/-- In the quotient of hyperbolic 3-space by the translations by `m w₁ + n w₂`, where `m` and `n`
are integers and `w₁`, `w₂` are linearly independent over `ℝ`, the neighbourhood of height `T` of
the cusp in the coordinate scaled by `a > 0` consists of the points of height greater than
`a * T`. -/
theorem proj_mem_cuspModel_iff {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) {a : ℝ} (ha : 0 < a)
    (T : ℝ) (p : UpperHalfSpace) :
    (cuspModel w₁ w₂ h).proj p ∈
      cuspNeighbourhood (cuspModel w₁ w₂ h) (isCuspHoroball_cuspModel h ha) T ↔ a * T < p.t := by
  rw [← (cuspModel w₁ w₂ h).proj_mem_image_setOf_lt_t_iff
    (fun γ hγ q => cuspModel_apply_t hγ q) (a * T) p, ← image_dilationMatrix_smul_setOf_lt a ha T]
  exact Iff.rfl

end Published3.Hyperbolic.CuspNeighbourhoodSanity
