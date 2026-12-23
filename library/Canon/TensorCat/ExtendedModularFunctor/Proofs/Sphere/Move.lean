/-
The cobordism of a morphism of standard spheres given by a motion of the plane.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Placement

/-!
# Moves of placed spheres

A morphism of standard spheres, read between two placements, is a map of the plane.  When a path
of maps of the plane at bounded distance from the identity, constant near the places, leads from
it to the end of a motion, this end represents it, and its cobordism is that of the motion between
the two rows.

## Main results

* `BordismPresentation.ModularFunctor.continuous_onSphere_family`.
* `BordismPresentation.ModularFunctor.represents_sphereDiffeo`.
* `BordismPresentation.ModularFunctor.exists_cylinderMor_eq_of_represents`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BordismB BordismB.ParametrizedSurface RibbonGraphB AlgebraicTopology
open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A continuous family of maps of the plane at bounded distance from the identity gives a
continuous family of maps of the sphere. -/
theorem continuous_onSphere_family {A : Type*} [TopologicalSpace A] {K : A → ℂ → ℂ}
    (hK : Continuous fun p : A × ℂ => K p.1 p.2) {R : ℝ} (hR : ∀ t w, ‖K t w - w‖ ≤ R) :
    Continuous fun p : A × (ClosedOrientedManifold.sphere 2).carrier => onSphere (K p.1) p.2 := by
  suffices h : Continuous fun p : A × OnePoint ℂ => OnePoint.map (K p.1) p.2 from
    sphereModel.continuous.comp
      (h.comp (continuous_fst.prodMk (sphereModel.symm.continuous.comp continuous_snd)))
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | infty =>
    show Tendsto _ _ (𝓝 (OnePoint.map (K t) OnePoint.infty))
    rw [OnePoint.map_infty, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
    have hmem : (fun w : ℂ => (w : OnePoint ℂ)) '' (closedBall 0 (r + R))ᶜ ∪ {OnePoint.infty} ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem (i := closedBall (0 : ℂ) (r + R))
        ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [continuousAt_snd hmem] with p hp
    rcases hp with ⟨w, hw, hwp⟩ | hp
    · rw [← hwp, OnePoint.map_some]
      refine Or.inl ⟨_, fun h => hw (mem_closedBall_zero_iff.2 ?_), rfl⟩
      have := norm_le_norm_add_norm_sub' w (K p.1 w)
      rw [norm_sub_rev] at this
      linarith [hR p.1 w, mem_closedBall_zero_iff.1 (hr h)]
    · rw [mem_singleton_iff.1 hp, OnePoint.map_infty]
      exact Or.inr rfl
  | coe w =>
    exact (Topology.IsOpenEmbedding.id.prodMap
      OnePoint.isOpenEmbedding_coe).continuousAt_iff (x := (t, w)).1
      (OnePoint.continuous_coe.comp hK).continuousAt

theorem bijective_onSphere {f : ℂ → ℂ} (hf : Bijective f) : Bijective (onSphere f) :=
  sphereModel.bijective.comp
    ((Equiv.optionCongr (Equiv.ofBijective f hf)).bijective.comp sphereModel.symm.bijective)

variable {S T : ParametrizedSurface} {n : ℕ} (π π' : Placement n) (P : StandardSphere S n)
  (Q : StandardSphere T n)

/-- **Moves.** The end of a motion represents a map that is `e` between two placements, if a path
`K` joins `e` to it. -/
theorem represents_sphereDiffeo {σ : S.index ≃ T.index} {h : DiscHomeo σ} {e : ℂ → ℂ}
    (he : ∀ z : ℂ, h.1 (P.model z) = Q.model (e z : ℂ)) (φ : PlaneMotion)
    (K : unitInterval → ℂ → ℂ) (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2)
    (hKb : ∀ t, Bijective (K t)) {R : ℝ} (hR : ∀ t w, ‖K t w - w‖ ≤ R)
    (hK0 : ∀ z, K 0 (π.planeHomeo z) = π'.planeHomeo (e z)) (hK1 : ∀ w, K 1 w = φ 1 w)
    (hfix : ∀ i < n, ∀ᶠ w in 𝓝 (π.pos i : ℂ), ∀ t, K t w = K 0 w) :
    (π.model P).Represents (π'.model Q) h (φ.sphereDiffeo 1) := by
  -- the point at infinity is fixed
  have hebij : Bijective e := by
    have hkey : π'.planeHomeo ∘ e = K 0 ∘ π.planeHomeo := funext fun z => (hK0 z).symm
    have hb : Bijective (π'.planeHomeo ∘ e) := hkey ▸ (hKb 0).comp π.planeHomeo.bijective
    exact (Bijective.of_comp_iff' π'.planeHomeo.bijective e).1 hb
  have hinf : h.1 (P.model OnePoint.infty) = Q.model OnePoint.infty := by
    obtain ⟨y, hy⟩ := Q.model.surjective (h.1 (P.model OnePoint.infty))
    rw [← hy]
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      obtain ⟨z, rfl⟩ := hebij.surjective w
      exact absurd (P.model.injective (h.1.injective (hy.symm.trans (he z).symm)))
        (OnePoint.infty_ne_coe z)
  let H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
      (ClosedOrientedManifold.sphere 2).carrier) :=
    ⟨fun p => onSphere (K p.1) p.2, continuous_onSphere_family hK hR⟩
  refine ⟨H, fun t => bijective_onSphere (hKb t), fun x => ?_, fun x => ?_, fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := (π.homeo P).surjective x
    show onSphere (K 0) (π.homeo P y) =
      π'.homeo Q (h.1 ((π.homeo P).symm (π.homeo P y)))
    rw [(π.homeo P).symm_apply_apply]
    obtain ⟨z, rfl⟩ := P.model.surjective y
    induction z using OnePoint.rec with
    | infty => rw [π.homeo_model_infty, hinf, π'.homeo_model_infty, onSphere_pole]
    | coe z => rw [π.homeo_model, he, π'.homeo_model, onSphere_spherePoint, hK0]
  · show onSphere (K 1) x = onSphere (φ 1) x
    rw [funext hK1]
  · obtain ⟨k, rfl⟩ := P.order.surjective i
    have h0 : (π.model P).disc (P.order k) 0 = spherePoint (π.pos k : ℂ) := by
      rw [π.model_disc P k (by simp), π.discMap_apply]
      congr 1
      apply Complex.ext <;> simp
    rw [h0]
    refine Eventually.filter_mono (isOpenEmbedding_spherePoint.map_nhds_eq (π.pos k : ℂ)).ge
      (eventually_map.2 ?_)
    filter_upwards [hfix k k.2] with w hw t
    show onSphere (K t) (spherePoint w) = onSphere (K 0) (spherePoint w)
    rw [onSphere_spherePoint, onSphere_spherePoint, hw t]

variable {C : Type u} (B B' : Boundary C) (l : T.index → C)

/-- A diffeomorphism that represents a map of standard spheres carries rows to rows. -/
theorem exists_surfaceIso_of_represents {σ : S.index ≃ T.index} {h : DiscHomeo σ}
    {d : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hd : (π.model P).Represents (π'.model Q) h d)
    (hB : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (σ (P.order k)), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B'.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π'.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (Q.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    ∃ g : SurfaceIso (faceSphere B) (faceSphere B'), g.toDiffeomorph = d := by
  let g' : SurfaceIso ((π.model P).decorate fun i => l (σ i)) ((π'.model Q).decorate l) :=
    { toDiffeomorph := d
      preserves := hd.preserves
      image_marks := hd.image_marks l
      comap_lagrangian := by
        have : Subsingleton
            (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
          subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
        have key : ∀ L L' : Submodule ℝ
            (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1), L = L' :=
          fun L L' => Submodule.ext fun x => by
            rw [Subsingleton.elim x 0]; simp
        exact key _ _ }
  exact ⟨((π.placeIso P B (fun i => l (σ i)) hB).trans g').trans (π'.placeIso Q B' l hB').symm,
    Diffeomorph.ext fun x => rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The cobordism of a morphism that a diffeomorphism `d` represents is `d` between two rows. -/
theorem exists_cylinderMor_eq_of_represents (f : Morphism S T)
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h) (hw : f.weight = 0)
    {d : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hd : (π.model P).Represents (π'.model Q) ⟨h, hf.fst⟩ d)
    (hB : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (f.perm (P.order k)), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B'.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π'.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (Q.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    ∃ g : SurfaceIso (faceSphere B) (faceSphere B'), g.toDiffeomorph = d ∧
      cylinderMor (π.model P) (π'.model Q) f l =
        Cob.ofIso (S := ⟨(π.model P).decorate fun i => l (f.perm i)⟩) (T := ⟨faceSphere B⟩)
            (π.placeIso P B (fun i => l (f.perm i)) hB).symm ≫
          Cob.ofIso (S := ⟨faceSphere B⟩) (T := ⟨faceSphere B'⟩) g ≫
            Cob.ofIso (S := ⟨faceSphere B'⟩) (T := ⟨(π'.model Q).decorate l⟩)
              (π'.placeIso Q B' l hB') := by
  obtain ⟨g, rfl⟩ := exists_surfaceIso_of_represents π π' P Q B B' l hd hB hB'
  refine ⟨g, rfl, ?_⟩
  rw [Cob.ofIso_comp_ofIso, Cob.ofIso_comp_ofIso]
  exact cylinderMor_eq_ofIso f l hf.snd hw _ hd

end BordismPresentation.ModularFunctor

end
