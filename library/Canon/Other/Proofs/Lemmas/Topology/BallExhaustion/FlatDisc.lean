import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A disc in the frontier of a ball is the bottom of a cylinder

By the Jordan–Schoenflies theorem a disc in the 2-sphere is complementary to a second one, so an
embedded 3-ball is a solid cylinder whose bottom is any given disc in its frontier.

## Main results

* `Canon.exists_cylinder_of_disc_in_frontier`.
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

/-- A disc in the 2-sphere is complementary to a second disc with the same rim. -/
theorem exists_complementary_disc {f : planeDisc → Sphere2} (hf : IsEmbedding f) :
    ∃ g : planeDisc → Sphere2, IsEmbedding g ∧
      f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1} ∧
      range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} ∧ range f ∪ range g = univ := by
  let ι := Complex.orthonormalBasisOneI.repr
  let r : Circle → planeDisc := fun z =>
    ⟨ι (z : ℂ), mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe])⟩
  have hr : range r = {p | ‖p.1‖ = 1} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      simp [r, Circle.norm_coe]
    · intro hp
      exact ⟨⟨ι.symm p.1, mem_sphere_zero_iff_norm.2 (by simpa using hp)⟩,
        Subtype.ext (by simp [r])⟩
  have hrc : Continuous r := by fun_prop
  have hri : Injective r := fun a b h => Subtype.ext (ι.injective (congrArg Subtype.val h))
  obtain ⟨f₁, f₂, hf₁, hf₂, hr₁, hr₂, hint, huniv⟩ := exists_discs_of_homeomorph_sphere
    (Homeomorph.Set.univ Sphere2) (hf.continuous.comp hrc) (hf.injective.comp hri) (subset_univ _)
  set rim := range (f ∘ r) with hrim
  have hfrim : f '' {p | ‖p.1‖ = 1} = rim := by rw [hrim, range_comp, hr]
  set V := f '' {p | ‖p.1‖ < 1}
  have hVrim : Disjoint V rim := disjoint_left.2 fun _ hy hy' => by
    obtain ⟨p, hp, rfl⟩ := hy
    rw [← hfrim] at hy'
    obtain ⟨q, hq, hqp⟩ := hy'
    rw [hf.injective hqp] at hq
    exact (ne_of_lt hp) hq
  have hVc : IsPreconnected V := by
    refine IsPreconnected.image ?_ _ hf.continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected using 1
    ext v
    simp +contextual [le_of_lt]
  -- the open disc lies off one of the two discs
  obtain ⟨g, hg, hgrim, hVg⟩ : ∃ g : planeDisc → Sphere2, IsEmbedding g ∧
      g '' {p | ‖p.1‖ = 1} = rim ∧ Disjoint V (range g) := by
    have hcl₁ : IsClosed (range f₁) := (isCompact_range hf₁.continuous).isClosed
    have hcl₂ : IsClosed (range f₂) := (isCompact_range hf₂.continuous).isClosed
    have hsub : V ⊆ (range f₁)ᶜ ∪ (range f₂)ᶜ := fun y hy => by
      rw [← compl_inter]
      exact fun h => disjoint_left.1 hVrim hy (hint h)
    rcases hVc.subset_or_subset hcl₁.isOpen_compl hcl₂.isOpen_compl
      (disjoint_left.2 fun y h h' => (huniv.ge (mem_univ y)).elim h h') hsub with h | h
    · exact ⟨f₁, hf₁, hr₁, disjoint_left.2 fun y hy => h hy⟩
    · exact ⟨f₂, hf₂, hr₂, disjoint_left.2 fun y hy => h hy⟩
  have hfg : range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1} := by
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
    · exact absurd hp (disjoint_left.1 hVg (mem_image_of_mem f h))
    · exact mem_image_of_mem f h
  refine ⟨g, hg, hfrim.trans hgrim.symm, hfg, ?_⟩
  obtain ⟨s⟩ := nonempty_homeomorph_sphere_of_discs hf hg (hfrim.trans hgrim.symm) hfg
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, hx⟩ := surjective_of_injective_sphere2 (j := fun x => (s.symm x : Sphere2))
    (continuous_subtype_val.comp s.symm.continuous)
    (Subtype.val_injective.comp s.symm.injective) y
  exact hx ▸ (s.symm x).2

/-- An embedded 3-ball is a solid cylinder whose bottom is a given disc in its frontier. -/
theorem exists_cylinder_of_disc_in_frontier {W : Type*} [TopologicalSpace W]
    (b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W) (d : planeDisc → W)
    (hb : IsEmbedding b) (hd : IsEmbedding d) (hdb : range d ⊆ b '' {v | ‖v.1‖ = 1}) :
    ∃ H : planeDisc × I → W, IsEmbedding H ∧ range H = range b ∧ ∀ x, H (x, 0) = d x := by
  let ι : Sphere2 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    inclusion sphere_subset_closedBall
  have hι : IsEmbedding ι := IsEmbedding.inclusion _
  have hdS : range d ⊆ range (b ∘ ι) := hdb.trans fun _ ⟨v, hv, hvb⟩ =>
    ⟨⟨v.1, mem_sphere_zero_iff_norm.2 hv⟩, hvb⟩
  let f : planeDisc → Sphere2 := fun x =>
    (hb.comp hι).toHomeomorph.symm ⟨d x, hdS (mem_range_self x)⟩
  have hf : IsEmbedding f := (hb.comp hι).toHomeomorph.symm.isEmbedding.comp (hd.codRestrict _ _)
  have hbf : ∀ x, b (ι (f x)) = d x := fun x => congrArg Subtype.val
    ((hb.comp hι).toHomeomorph.apply_symm_apply ⟨d x, hdS (mem_range_self x)⟩)
  obtain ⟨g, hg, hrim, hint, huniv⟩ := exists_complementary_disc hf
  obtain ⟨g', hg', hgr, hfg⟩ := exists_disc_eq_on_rim hf hg hrim
  rw [← hgr] at hint huniv
  obtain ⟨θ, hθc, hθi, hθr, hθ0, -⟩ := exists_cylinderFrontier_map hf hg' hfg hint
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  -- the map of the frontier as a homeomorphism of the sphere
  have hΘR : ∀ u : Sphere2, Θ.symm (ι u) ∈ cylinderFrontier := fun u => (hΘ _).1 (by
    rw [Θ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 u.2)
  let a : Sphere2 → Sphere2 := fun u => θ (Θ.symm (ι u))
  have ha : Continuous a :=
    hθc.comp_continuous (Θ.symm.continuous.comp hι.continuous) hΘR
  have hab : Bijective a := ⟨fun u v h => hι.injective (Θ.symm.injective (hθi (hΘR u) (hΘR v) h)),
    surjective_of_injective_sphere2 ha
      fun u v h => hι.injective (Θ.symm.injective (hθi (hΘR u) (hΘR v) h))⟩
  let φ : Sphere2 ≃ₜ Sphere2 := ha.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a hab)
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := (radialHomeomorph φ).subtype fun x => by simp
  refine ⟨b ∘ r ∘ Θ, hb.comp (r.isEmbedding.comp Θ.isEmbedding),
    (r.surjective.comp Θ.surjective).range_comp b, fun x => ?_⟩
  have hx : ‖(Θ (x, 0)).1‖ = 1 := (hΘ _).2 (.inr (.inl rfl))
  let u : Sphere2 := ⟨(Θ (x, 0)).1, mem_sphere_zero_iff_norm.2 hx⟩
  have h1 : r (Θ (x, 0)) = ι (φ u) := Subtype.ext (radialHomeomorph_coe φ u)
  have h2 : φ u = f x := by
    show θ (Θ.symm (Θ (x, 0))) = f x
    rw [Θ.symm_apply_apply, hθ0]
  simp only [comp_apply, h1, h2, hbf]

end Canon
