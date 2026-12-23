/-
Standard structures of one marked surface with the same halves read vectors alike.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Isotopy
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HalvesChange

/-!
# Vectors depend on the halves alone

Two families of discs of one marked surface may both make it a standard sphere with holes.  If the
holes come in the same order and the halves are the same, the two identifications with the sphere
of the row are isotopic after a motion of the sphere which keeps the marks and their rays.  So a
morphism into the word gives one vector of the decorated marked surface, whatever discs are used.

## Main results

* `FarTopology.ConformalBlocks.Skein.DiscFamily.exists_rowCylinder`: the identification with the
  sphere of the row as a cylinder, and what it does to the vectors.
* `FarTopology.ConformalBlocks.Skein.DiscFamily.map_readVec_eq_of_sides`: one vector.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR
open Set Filter Function
open BordismPresentation.ModularFunctor RibbonGraphB
open DefectTQFT.MappingCylinder (SameRays)
open TensorCat (tensorWord)
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

open ParametrizedSurface (StandardSphere Morphism)

/-- The points of the row on the face are the marks at its places, framed downwards. -/
theorem exists_place_of_mem_faceSphere {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (B : Boundary C) (l : S.index → C)
    (hB : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    {p : MarkedPoint C (faceSphere B).surface} (hp : p ∈ (faceSphere B).marks) :
    ∃ k : Fin n, p.pt = spherePoint ((wordPlacement n).pos k : ℂ) ∧
      (p.vec : EuclideanSpace ℝ (Fin 2)) = rowVector ((wordPlacement n).pos k) := by
  set π := wordPlacement n
  have h : p ∈ ((π.model P).decorate l).marks := by
    rw [← (π.placeIso P B l hB).image_marks]
    exact ⟨p, hp, MarkedPoint.map_refl p⟩
  obtain ⟨i, rfl⟩ := h
  obtain ⟨k, rfl⟩ := P.order.surjective i
  have hA : HasFDerivAt (π.discMap k.2)
      (stretch (π.slope k / 2) 1 (by have := (π.slope_mem k k.2).1; positivity) one_ne_zero :
        ℂ →L[ℝ] ℂ) (0 : ℂ) :=
    (ContinuousLinearEquiv.hasFDerivAt _).const_add _
  have hd0 : π.discMap k.2 (0 : ℂ) = (π.pos k : ℂ) := by
    apply Complex.ext <;> simp [Placement.discMap_apply]
  refine ⟨k, (π.model_disc P k (by simp)).trans (congrArg spherePoint hd0), ?_⟩
  show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((π.model P).disc (P.order k)) 0 (-Complex.I) :
    EuclideanSpace ℝ (Fin 2)) = _
  refine (mfderiv_apply_of_eventuallyEq_spherePoint (π.eventuallyEq_disc P k (by simp)) hA hd0
    _).trans (congrArg _ ?_)
  apply Complex.ext <;> simp [stretch_apply]

namespace DiscFamily

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {η : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  {Th : GraphTheory C} {e : ∀ S : DecoratedSurface C, Th.functor.obj ⟨S⟩ ≃ₗ[ℂ] obj S}
  {S : MarkedSurface} {n : ℕ} (D : DiscFamily S)

/-- **The identification with the model of the row as a cylinder**: a diffeomorphism isotopic,
resting near the points, to the homeomorphism of the standard structure; its cylinder takes the
vector of a morphism to its vector on the placed sphere. -/
theorem exists_placedCylinder (hZ : IsGraphFunctor obj map μ η)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (M₀ : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere D.parametrized n) (δ : SurfaceDecoration S) (c : S.points → C) :
    ∃ d : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier,
      S.surface.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation d ∧
      (∃ (H : C(I × S.surface.carrier, (ClosedOrientedManifold.sphere 2).carrier))
          (U : Set S.surface.carrier),
        (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = d x) ∧
        (∀ x, H (1, x) = (wordPlacement n).homeo P x) ∧ IsOpen U ∧
        (∀ x : S.points, (x : S.surface.carrier) ∈ U) ∧ ∀ s, ∀ x ∈ U, H (s, x) = d x) ∧
      (∀ x : S.points, d x = (wordModel P).disc x 0 ∧ ∃ r : ℝ, 0 < r ∧
        (mfderiv (𝓡 2) (𝓡 2) d x (δ x).1 : EuclideanSpace ℝ (Fin 2)) =
          r • ((wordModel P).framing x : EuclideanSpace ℝ (Fin 2))) ∧
      ∃ A : DecoratedCobordism (δ.decorate c univ) ((wordModel P).decorate c),
        A.IsMappingCylinder d ∧ Injective (map A).hom ∧
        ∀ B : DecoratedCobordism (D.model.decorate c) (δ.decorate c univ),
          B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) → ∀ u,
            (map A).hom ((map B).hom (e _ (D.readVec M₀ hθ hproj P c u))) =
              e _ (placedVec M₀ hθ hproj P c _ (boundary_wordRow_ofFn P c) u) := by
  let h : ParametrizedSurface.DiscHomeo (Morphism.id D.parametrized).perm :=
    ⟨Homeomorph.refl _, ParametrizedSurface.isDiscHomeo_refl⟩
  obtain ⟨d, N, hd, hN⟩ : ∃ (d : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
      (N : DecoratedCobordism (D.model.decorate c) ((wordModel P).decorate c)),
      D.model.Represents (wordModel P) h d ∧
      IsWeightedCylinder (S := D.model.decorate c) (T := (wordModel P).decorate c) N d 0 :=
    exists_cylinder_represents D.model (wordModel P) h 0 c
  have hNcyl : N.IsMappingCylinder d := by
    have h1 := hN.1
    rwa [show ({ N with weight := 0 } : DecoratedCobordism _ _) = N by
      cases N; cases hN.2; rfl] at h1
  have hcyl : cylinderMor D.model (wordModel P) (Morphism.id D.parametrized) c =
      Cob.homMk (S := ⟨D.model.decorate c⟩) (T := ⟨(wordModel P).decorate c⟩) N hN.isAdmissible :=
    cylinderMor_eq_homMk (Morphism.id D.parametrized) c rfl hd hN
  obtain ⟨AD, hAD⟩ := D.exists_cylinder δ c
  have hsub : ∀ L L' : Submodule ℝ
      (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1), L = L' := by
    have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact fun L L' => Submodule.ext fun x => by rw [Subsingleton.elim x 0]; simp
  have hmarks : SameRays (MarkedPoint.map d '' (D.model.decorate c).marks)
      ((wordModel P).decorate c).marks := by
    rw [show MarkedPoint.map d '' (D.model.decorate c).marks = ((wordModel P).decorate c).marks
      from hd.image_marks c]
    exact SameRays.refl _
  obtain ⟨A, hA, hAe⟩ := DefectTQFT.MappingCylinder.comp_of_sameRays
    (R := δ.decorate c univ) (S := D.model.decorate c) (T := (wordModel P).decorate c) (g := d)
    hd.preserves (hsub _ _) hmarks hZ
    (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ⟨AD, hAD, rfl⟩ ⟨N, hNcyl, rfl⟩
  have hN' : ∀ y, (map N).hom (e _ y) = e _ (Th.functor.map
      (cylinderMor D.model (wordModel P) (Morphism.id D.parametrized) c) y) := fun y => by
    rw [hcyl]
    exact (he N hN.isAdmissible y).symm
  refine ⟨d, hd.preserves, ?_, fun x => ⟨?_, ?_⟩, A, hA, ?_, fun B hBc u => ?_⟩
  · obtain ⟨H, hbij, h0, h1, hfix⟩ : ∃ H : C(I × S.surface.carrier,
        (ClosedOrientedManifold.sphere 2).carrier), (∀ t, Bijective fun x => H (t, x)) ∧
        (∀ x, H (0, x) = (wordPlacement n).homeo P x) ∧ (∀ x, H (1, x) = d x) ∧
        ∀ x : S.points, ∀ᶠ y in 𝓝 (D.model.disc x 0 : S.surface.carrier),
          ∀ t, H (t, y) = H (0, y) := hd
    refine ⟨⟨fun p => H (unitInterval.symm p.1, p.2), by fun_prop⟩,
      interior {x | ∀ t, H (t, x) = H (0, x)}, fun s => hbij (unitInterval.symm s),
      fun x => ?_, fun x => ?_, isOpen_interior, fun x => ?_, fun s x hx => ?_⟩
    · show H (unitInterval.symm 0, x) = d x
      rw [unitInterval.symm_zero, h1]
    · show H (unitInterval.symm 1, x) = _
      rw [unitInterval.symm_one, h0]
    · refine mem_interior_iff_mem_nhds.2 ?_
      have hx := hfix x
      rwa [show D.model.disc x 0 = (x : S.surface.carrier) from
        (congrArg (D.disc x) (mul_zero _)).trans (D.isMarkedDisc x).1] at hx
    · show H (unitInterval.symm s, x) = d x
      rw [interior_subset hx (unitInterval.symm s), ← h1, interior_subset hx 1]
  · have hm := congrArg MarkedPoint.pt (hd.map_mark x (c x))
    exact (congrArg d ((congrArg (D.disc x) (mul_zero _)).trans (D.isMarkedDisc x).1)).symm.trans hm
  · obtain ⟨hP, e₁⟩ := (D.isMarkedDisc x).2.2.2.2.1
    obtain ⟨hv, e₂⟩ := (δ x).2
    obtain ⟨r, hr, e₃⟩ := ((ray_eq_iff hv hP).1 (e₂.trans e₁.symm)).exists_pos_right hv hP
    refine ⟨r, hr, ?_⟩
    have h2 := congrArg (fun p : MarkedPoint C (wordModel P).surface =>
      (p.vec : EuclideanSpace ℝ (Fin 2))) (hd.map_mark x (c x))
    have hx : D.model.disc x 0 = (x : S.surface.carrier) :=
      (congrArg (D.disc x) (mul_zero _)).trans (D.isMarkedDisc x).1
    have key : ∀ y : S.surface.carrier, y = x → ∀ w : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) d y w : EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) d x w := by
      rintro y rfl w
      rfl
    have h3 := (key _ hx (D.model.framing x)).symm.trans h2
    refine ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv (𝓡 2) (𝓡 2) d x w : EuclideanSpace ℝ (Fin 2)))
      (e₃.trans (congrArg (r • ·) (D.framing_model x).symm))).trans
        (ContinuousLinearMap.map_smul _ _ _)).trans (congrArg (r • ·) h3)
  · have := isIso_cylinderMor D.model (wordModel P) (Morphism.id D.parametrized) c
    have hinjN : Injective (map N).hom := fun y y' hy => by
      rw [← (e _).apply_symm_apply y, ← (e _).apply_symm_apply y', hN', hN'] at hy
      rw [(FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (asIso
        (cylinderMor D.model (wordModel P) (Morphism.id D.parametrized) c)))).injective
          ((e _).injective hy) |> (e _).symm.injective]
    have hinjD : Injective (map AD).hom := by
      obtain ⟨B, hBc⟩ := D.exists_cylinder_symm δ c
      exact LeftInverse.injective (g := (map B).hom) fun x =>
        congrArg (fun f => f.hom x) (D.map_comp_cylinders hZ δ c hAD hBc).1
    show Injective (map A).hom
    rw [show map A = map AD ≫ map N from hAe]
    exact hinjN.comp hinjD
  · rw [show map A = map AD ≫ map N from hAe]
    show (map N).hom ((map AD).hom ((map B).hom _)) = _
    rw [show ∀ x, (map AD).hom ((map B).hom x) = x from fun x =>
      congrArg (fun f => f.hom x) (D.map_comp_cylinders hZ δ c hAD hBc).2, hN']
    refine congrArg (e _) ?_
    show Th.functor.map _ (Th.functor.map _ (Th.functor.map _ _)) = _
    refine (congrArg (Th.functor.map _) ((map_map_apply Th _ _ _).trans
      (congrArg (fun φ => Th.functor.map φ _) (cylinderMor_id_comp (wordModel P) _ D.model
        (Morphism.id D.parametrized) c)))).trans ((map_map_apply Th _ _ _).trans ?_)
    refine (congrArg (fun φ => Th.functor.map φ _) (cylinderMor_id_comp_id (wordModel P) D.model
      c)).trans ?_
    exact (ConcreteCategory.congr_hom (Th.functor.map_id _) _).trans rfl

/-- **The identification with the sphere of the row as a cylinder**: it takes the vector of a
morphism to the ball with it. -/
theorem exists_rowCylinder (hZ : IsGraphFunctor obj map μ η)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (M₀ : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere D.parametrized n) (δ : SurfaceDecoration S) (c : S.points → C)
    {L : List C} (hL : L = List.ofFn fun k => c (P.order k)) :
    ∃ d : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier,
      S.surface.orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation d ∧
      (∃ (H : C(I × S.surface.carrier, (ClosedOrientedManifold.sphere 2).carrier))
          (U : Set S.surface.carrier),
        (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = d x) ∧
        (∀ x, H (1, x) = (wordPlacement n).homeo P x) ∧ IsOpen U ∧
        (∀ x : S.points, (x : S.surface.carrier) ∈ U) ∧ ∀ s, ∀ x ∈ U, H (s, x) = d x) ∧
      (∀ x : S.points, d x = spherePoint ((wordPlacement n).pos (P.order.symm x) : ℂ) ∧
        ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 2) (𝓡 2) d x (δ x).1 : EuclideanSpace ℝ (Fin 2)) =
          r • rowVector ((wordPlacement n).pos (P.order.symm x))) ∧
      ∃ A : DecoratedCobordism (δ.decorate c univ)
          (faceSphere (RibbonDiagramB.boundary (wordRow L))),
        A.IsMappingCylinder d ∧ Injective (map A).hom ∧
        ∀ B : DecoratedCobordism (D.model.decorate c) (δ.decorate c univ),
          B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) → ∀ u,
            (map A).hom ((map B).hom (e _
              (D.readVec M₀ hθ hproj P c (u ≫ eqToHom (congrArg tensorWord hL))))) =
              e _ (wordBall M₀ hθ hproj L u) := by
  subst hL
  set π := wordPlacement n
  set B₀ := RibbonDiagramB.boundary (wordRow (List.ofFn fun k => c (P.order k)))
  have hB := boundary_wordRow_ofFn P c
  obtain ⟨d, hd, hH, hmark, A₁, hA₁, hinj, hA₁u⟩ :=
    D.exists_placedCylinder hZ he M₀ hθ hproj P δ c
  let g : SurfaceIso ((wordModel P).decorate c) (faceSphere B₀) := (π.placeIso P B₀ c hB).symm
  obtain ⟨A₀, hA₀, hA₀cyl⟩ := DecoratedCobordism.exists_isMappingCylinder g
  have hA₀' : ∀ y, (map A₀).hom (e _ y) = e _ (Th.functor.map (Cob.ofIso
      (L := cobordismLaws C) (S := ⟨(wordModel P).decorate c⟩) (T := ⟨faceSphere B₀⟩) g) y) :=
    fun y => by
      rw [Cob.ofIso_eq_homMk (S := ⟨(wordModel P).decorate c⟩) (T := ⟨faceSphere B₀⟩) g hA₀
        hA₀cyl]
      exact (he A₀ hA₀ y).symm
  have hgrays : SameRays (MarkedPoint.map g.toDiffeomorph '' ((wordModel P).decorate c).marks)
      (faceSphere B₀).marks := by
    rw [g.image_marks]
    exact SameRays.refl _
  obtain ⟨A, hA, hAe⟩ := DefectTQFT.MappingCylinder.comp_of_sameRays
    (R := δ.decorate c univ) (S := (wordModel P).decorate c) (T := faceSphere B₀)
    (g := g.toDiffeomorph) g.preserves g.comap_lagrangian hgrays hZ
    (f := d) ⟨A₁, hA₁, rfl⟩ ⟨A₀, hA₀cyl, rfl⟩
  have hA' : A.IsMappingCylinder d := by
    have e₁ : (d.trans g.toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier) = d := Diffeomorph.ext fun _ => rfl
    exact (congrArg A.IsMappingCylinder e₁).mp hA
  refine ⟨d, hd, hH, fun x => ?_, A, hA', ?_, fun B hBc u => ?_⟩
  · obtain ⟨hx, r, hr, hv⟩ := hmark x
    obtain ⟨k, hpt, hvec⟩ := exists_place_of_mem_faceSphere P B₀ c hB
      (p := (wordModel P).mark x (c x)) (by
        rw [← g.image_marks]
        exact ⟨_, mem_range_self x, MarkedPoint.map_refl _⟩)
    obtain ⟨j, rfl⟩ := P.order.surjective x
    have hd0 : π.discMap j.2 (0 : ℂ) = (π.pos j : ℂ) := by
      apply Complex.ext <;> simp [Placement.discMap_apply]
    have hk : π.pos k = π.pos j := Complex.ofReal_injective (injective_spherePoint
      (hpt.symm.trans ((π.model_disc P j (by simp)).trans (congrArg spherePoint hd0))))
    rw [hk] at hpt hvec
    rw [P.order.symm_apply_apply]
    exact ⟨hx.trans hpt, r, hr, hv.trans (congrArg (r • ·) hvec)⟩
  · have : IsIso (Cob.ofIso (L := cobordismLaws C) (S := ⟨(wordModel P).decorate c⟩)
        (T := ⟨faceSphere B₀⟩) g) := (Cob.isoMk _).isIso_hom
    have hinj₀ : Injective (map A₀).hom := fun y y' hy => by
      rw [← (e _).apply_symm_apply y, ← (e _).apply_symm_apply y', hA₀', hA₀'] at hy
      rw [(FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (asIso
        (Cob.ofIso (L := cobordismLaws C) (S := ⟨(wordModel P).decorate c⟩)
          (T := ⟨faceSphere B₀⟩) g)))).injective ((e _).injective hy) |> (e _).symm.injective]
    show Injective (map A).hom
    rw [show map A = map A₁ ≫ map A₀ from hAe]
    exact hinj₀.comp hinj
  · rw [show map A = map A₁ ≫ map A₀ from hAe]
    show (map A₀).hom ((map A₁).hom _) = _
    simp only [eqToHom_refl, Category.comp_id]
    rw [hA₁u B hBc, hA₀']
    refine congrArg (e _) ?_
    show Th.functor.map _ (Th.functor.map _ _) = _
    rw [BordismPresentation.ModularFunctor.map_map_apply, Cob.ofIso_comp_ofIso, SurfaceIso.trans_symm,
      Cob.ofIso_refl,
      CategoryTheory.Functor.map_id]
    rfl

variable {D} in
/-- **One vector**: standard structures with the same order and the same halves give a morphism
one vector of the decorated marked surface. -/
theorem map_readVec_eq_of_sides (hZ : IsGraphFunctor obj map μ η)
    (he : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (hM : M.IsAdmissible) x,
      e T (Th.functor.map (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M hM) x) = (map M).hom (e S x))
    (M₀ : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    {D' : DiscFamily S} (P : StandardSphere D.parametrized n)
    (Q : StandardSphere D'.parametrized n) (horder : ∀ k, Q.order k = P.order k)
    (hlow : Q.lower = P.lower) (hupp : Q.upper = P.upper) (δ : SurfaceDecoration S)
    (c : S.points → C) {B : DecoratedCobordism (D.model.decorate c) (δ.decorate c univ)}
    (hB : B.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    {B' : DecoratedCobordism (D'.model.decorate c) (δ.decorate c univ)}
    (hB' : B'.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hc : (List.ofFn fun k => c (P.order k)) = List.ofFn fun k => c (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => c (P.order k))) :
    (map B).hom (e _ (D.readVec M₀ hθ hproj P c u)) =
      (map B').hom (e _
        (D'.readVec M₀ hθ hproj Q c (u ≫ eqToHom (congrArg tensorWord hc)))) := by
  set π := wordPlacement n
  obtain ⟨d, hd, ⟨H, U, hH, hH0, hH1, hU, hUS, hrest⟩, hmark, A, hA, hinj, hAu⟩ :=
    D.exists_rowCylinder hZ he M₀ hθ hproj P δ c rfl
  obtain ⟨d', hd', ⟨H', U', hH', hH'0, hH'1, hU', hU'S, hrest'⟩, hmark', A', hA', -, hA'u⟩ :=
    D'.exists_rowCylinder hZ he M₀ hθ hproj Q δ c hc
  have hat : ∀ k : Fin n, ∃ x : S.points, P.order.symm x = k ∧ Q.order.symm x = k := fun k =>
    ⟨P.order k, P.order.symm_apply_apply k,
      (congrArg Q.order.symm (horder k).symm).trans (Q.order.symm_apply_apply k)⟩
  have hsymm : ∀ k : Fin n, ∃ x : S.points, d.symm (spherePoint (π.pos k : ℂ)) = x := fun k => by
    obtain ⟨x, hx, -⟩ := hat k
    exact ⟨x, by rw [← hx, ← (hmark x).1, d.symm_apply_apply]⟩
  let E : Finset ℝ := Finset.univ.image fun k : Fin n => π.pos k
  have hE : ∀ a ∈ E, ∃ k : Fin n, π.pos k = a := fun a ha => by simpa [E] using ha
  have hsign : ∀ {x y : ℝ}, (0 ≤ x ↔ 0 ≤ y) → (x ≤ 0 ↔ y ≤ 0) →
      SignType.sign x = SignType.sign y := fun {x y} h1 h2 => by
    rcases lt_trichotomy x 0 with h | h | h
    · rw [sign_neg h, sign_neg (not_le.1 (mt h1.2 (not_le.2 h)))]
    · rw [h, le_antisymm (h2.1 h.le) (h1.1 h.ge)]
    · rw [sign_pos h, sign_pos (not_le.1 (mt h2.2 (not_le.2 h)))]
  obtain ⟨Ξ, hΞ, hΞ0, hΞE, K, V, hK, hK0, hK1, hV, hVE, hKV⟩ := exists_isotopy_of_sides d d' hd hd'
    E (fun a ha => by
      obtain ⟨k, rfl⟩ := hE a ha
      obtain ⟨x, hx, hx'⟩ := hat k
      obtain ⟨h1, h2⟩ := hmark x
      obtain ⟨h1', h2'⟩ := hmark' x
      rw [hx] at h1 h2
      rw [hx'] at h1' h2'
      exact ⟨_, (δ x).1, h1, h1', h2, h2'⟩)
    (π.homeo P) (π.homeo Q) H H' hH hH0 hH1 hU
    (fun a ha => by
      obtain ⟨k, rfl⟩ := hE a ha
      obtain ⟨x, hx⟩ := hsymm k
      rw [hx]; exact hUS x)
    hrest hH' hH'0 hH'1 hU'
    (fun a ha => by
      obtain ⟨k, rfl⟩ := hE a ha
      obtain ⟨x, hx⟩ := hsymm k
      rw [hx]; exact hU'S x) hrest' fun x =>
      hsign
        ((π.upper_iff P x).trans
          ((Set.ext_iff.1 hupp x).symm.trans (π.upper_iff Q x).symm))
        ((π.lower_iff P x).trans
          ((Set.ext_iff.1 hlow x).symm.trans (π.lower_iff Q x).symm))
  have hmarks : ∀ p ∈ (faceSphere (RibbonDiagramB.boundary
      (wordRow (List.ofFn fun k => c (P.order k))))).marks, ∃ a ∈ E,
      p.pt = spherePoint (a : ℂ) ∧ (p.vec : EuclideanSpace ℝ (Fin 2)) = rowVector a := by
    intro p hp
    obtain ⟨k, h1, h2⟩ := exists_place_of_mem_faceSphere P _ c (boundary_wordRow_ofFn P c) hp
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), h1, h2⟩
  have hA₁ := DefectTQFT.MappingCylinder.trans_isotopy hA Ξ hΞ hΞ0
    (fun t p hp => by
      obtain ⟨a, ha, h1, -⟩ := hmarks p hp
      rw [h1]
      exact (hΞE a ha t).1)
    (fun t p hp => by
      obtain ⟨a, ha, h1, h2⟩ := hmarks p hp
      obtain ⟨r, hr, h3⟩ := (hΞE a ha t).2
      refine ⟨r, hr, ?_⟩
      show (mfderiv (𝓡 2) (𝓡 2) (Ξ t) p.pt p.vec : EuclideanSpace ℝ (Fin 2)) = r • _
      rw [h1, h2]
      exact h3)
  have hmap : map A = map A' := hZ.map_congr A A' <| isDiffeomorphic_of_isotopy hA₁ hA' K hK hK0
    hK1 (U := (d.trans (Ξ 1)) '' V) ((d.trans (Ξ 1)).toHomeomorph.isOpenMap _ hV)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨a, ha, h1, -⟩ := hmarks p hp
      refine ⟨d.symm (spherePoint (a : ℂ)), hVE a ha, ?_⟩
      show Ξ 1 (d (d.symm _)) = _
      rw [d.apply_symm_apply, (hΞE a ha 1).1, h1])
    fun t x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      obtain rfl := (d.trans (Ξ 1)).injective hyx
      exact (hKV t y hy).trans (hK0 y)
  refine hinj ?_
  have h1 := hAu B hB u
  simp only [eqToHom_refl, Category.comp_id] at h1
  rw [h1, ← hA'u B' hB' u, hmap]

end DiscFamily

end FarTopology.ConformalBlocks.Skein

end
