/-
An isomorphism of the groups of two structures of finite volume is a conjugation.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity

/-!
# Isomorphisms of the groups of structures of finite volume

The group of a complete hyperbolic structure of finite volume is a torsion-free lattice of the
upper half-space: the volume bounds the number of separated points of the thick part.  So by
Mostow–Prasad rigidity an isomorphism between two such groups is the conjugation by an isometry.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv`
-/

noncomputable section

open Hyperbolic MeasureTheory Metric Set
open scoped ENNReal

namespace VolumeConjecture.Expansion.SmallKnots

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The points of the thick part with separated orbits are bounded in number by the volume. -/
theorem exists_card_le_of_volume_ne_top (S : CompleteStructure X) (hS : S.volume ≠ ⊤) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ s : Finset UpperHalfSpace,
      (∀ x ∈ s, ∀ g ∈ S.Γ, g ≠ 1 → δ ≤ dist (g x) x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g ∈ S.Γ, δ ≤ dist (g x) y) → s.card ≤ N := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  set v := volume (ball o (δ / 2))
  have hv : v ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 (half_pos hδ))).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv hS
  refine ⟨N, fun s hthick hsep => ?_⟩
  by_contra! hs
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ S.Γ, ∀ p ∈ ball x (δ / 2), g p ∈ ball y (δ / 2) →
      x = y ∧ g = 1 := fun x hx y hy g hg p hp hq => by
    rw [mem_ball] at hp hq
    have hd : dist (g x) y < δ := by
      have := dist_triangle (g x) (g p) y
      rw [g.dist_eq, dist_comm x p] at this
      linarith
    have hxy : x = y := by_contra fun hne => hd.not_ge (hsep x hx y hy hne g hg)
    subst hxy
    exact ⟨rfl, by_contra fun hne => hd.not_ge (hthick x hx g hg hne)⟩
  have hle : volume (⋃ x ∈ s, ball x (δ / 2)) ≤ S.volume := by
    refine le_iSup₂_of_le _ ⟨s.measurableSet_biUnion fun _ _ => measurableSet_ball,
      fun g hg hne => Set.disjoint_left.2 ?_⟩ le_rfl
    rintro _ ⟨p, hp, rfl⟩ hgp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨y, hy, hgp⟩ := mem_iUnion₂.1 hgp
    exact hne (key x hx y hy g hg p hp hgp).2
  have hdisj : (s : Set UpperHalfSpace).PairwiseDisjoint fun x => ball x (δ / 2) :=
    fun x hx y hy hne => Set.disjoint_left.2 fun p hp hq =>
      hne (key x hx y hy 1 S.Γ.one_mem p hp hq).1
  rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball,
    Finset.sum_congr rfl fun x _ => UpperHalfSpace.volume_ball_eq x o (δ / 2), Finset.sum_const,
    nsmul_eq_mul] at hle
  refine (hN.trans_le ?_).not_ge hle
  gcongr

/-- The group of a structure of finite volume is a torsion-free lattice of `U³`. -/
theorem isTorsionFreeLattice_map (S : CompleteStructure X) (hS : S.volume ≠ ⊤) :
    HalfSpaceModel.IsTorsionFreeLattice (S.Γ.map conjUpperHalfSpace) := by
  classical
  set ι := upperHalfSpaceIsometryEquiv
  have hd : ∀ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) p q,
      dist (conjUpperHalfSpace g (ι p)) (ι q) = dist (g p) q := fun g p q => by
    rw [conjUpperHalfSpace_apply, ι.dist_eq]
  refine ⟨?_, fun x R => ?_, fun δ hδ => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ x hx
    obtain ⟨p, rfl⟩ := ι.surjective x
    rw [conjUpperHalfSpace_apply] at hx
    rw [S.free g hg p (ι.injective hx), map_one]
  · obtain ⟨p, rfl⟩ := ι.surjective x
    refine ((S.properlyDiscontinuous p |R|).image conjUpperHalfSpace).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, hR⟩
    rw [hd] at hR
    exact ⟨g, ⟨hg, g p, mem_image_of_mem _ (mem_closedBall_self (abs_nonneg R)),
      mem_closedBall.2 (hR.trans (le_abs_self R))⟩, rfl⟩
  · obtain ⟨N, hN⟩ := exists_card_le_of_volume_ne_top S hS hδ
    refine ⟨N, fun s h1 h2 => ?_⟩
    have himg : ∀ {x}, x ∈ s.image ι.symm → ι x ∈ s := fun hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rwa [ι.apply_symm_apply]
    rw [← Finset.card_image_of_injective s ι.symm.injective]
    refine hN _ (fun x hx g hg hne => ?_) fun x hx y hy hxy g hg => ?_
    · rw [← hd]
      refine h1 _ (himg hx) _ ⟨g, hg, rfl⟩ fun h => hne (IsometryEquiv.ext fun p => ι.injective ?_)
      rw [← conjUpperHalfSpace_apply, h]
      rfl
    · rw [← hd]
      exact h2 _ (himg hx) _ (himg hy) (fun h => hxy (ι.injective h)) _ ⟨g, hg, rfl⟩

/-- **Rigidity.** An isomorphism of the groups of two structures of finite volume is the
conjugation by an isometry. -/
theorem exists_conj_of_mulEquiv (S : CompleteStructure X) (S' : CompleteStructure Y)
    (hS : S.volume ≠ ⊤) (hS' : S'.volume ≠ ⊤) (θ : S.Γ ≃* S'.Γ) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ γ : S.Γ, (θ γ).1 = h * γ.1 * h⁻¹ := by
  set ι := upperHalfSpaceIsometryEquiv
  have hinj : Function.Injective conjUpperHalfSpace := fun g g' h => IsometryEquiv.ext fun p =>
    ι.injective (by rw [← conjUpperHalfSpace_apply, h, conjUpperHalfSpace_apply])
  set r := conjUpperHalfSpace.comp S.Γ.subtype with hr
  set r' := (conjUpperHalfSpace.comp S'.Γ.subtype).comp θ.toMonoidHom with hr'
  have hrr : r.range = S.Γ.map conjUpperHalfSpace := by
    rw [hr, MonoidHom.range_comp, Subgroup.range_subtype]
  have hrr' : r'.range = S'.Γ.map conjUpperHalfSpace := by
    rw [hr', MonoidHom.range_comp, MonoidHom.range_eq_top.2 θ.surjective, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype]
  obtain ⟨Φ, hΦ⟩ := HalfSpaceModel.exists_conj_isometry_of_lattice le_rfl r r'
    (hinj.comp Subtype.val_injective) ((hinj.comp Subtype.val_injective).comp θ.injective)
    (hrr ▸ isTorsionFreeLattice_map S hS) (hrr' ▸ isTorsionFreeLattice_map S' hS')
  refine ⟨ι.trans (Φ.trans ι.symm), fun γ => IsometryEquiv.ext fun p => ι.injective ?_⟩
  show ι ((θ γ).1 p) = ι (ι.symm (Φ (ι (γ.1 (ι.symm (Φ.symm (ι p)))))))
  have h := hΦ γ (Φ.symm (ι p))
  rw [Φ.apply_symm_apply] at h
  rw [ι.apply_symm_apply, ← conjUpperHalfSpace_apply γ.1, ι.apply_symm_apply,
    ← conjUpperHalfSpace_apply]
  exact h.symm

end VolumeConjecture.Expansion.SmallKnots

end
