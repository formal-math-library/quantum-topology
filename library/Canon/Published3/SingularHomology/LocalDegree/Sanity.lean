import Canon.Published3.SingularHomology.LocalDegree
import Canon.Published3.SingularHomology.SphereDegree.Sanity
import Canon.Lemmas.SingularHomology.LocalMap

/-!
# Tests for the local degree of a map of spheres

The local degree is the only integer by which the map can act on the local homology, and it depends
only on the map near the point, not on the neighbourhoods in which it is taken. If no other point
has the same value, it is the degree. It is `1` for the identity, `2` for the squaring map at the
pole, `-1` for the conjugation of the circle, and `1` at a point of the open hemisphere for the map
that folds the sphere onto this hemisphere, though this map has the degree `0`. A constant map has
no local degree.
-/

namespace Published3.LocalDegreeSanity

open CategoryTheory Metric AlgebraicTopology Topology

/-- An endomorphism that acts as the multiplication by `d` under one functor does so under every
isomorphic functor. -/
theorem map_eq_zsmul_of_natIso {C : Type*} [Category C] {F G : C ⥤ ModuleCat.{0} ℤ} (η : F ≅ G)
    {X : C} (f : X ⟶ X) {d : ℤ} (h : ∀ α, (G.map f).hom α = d • α) (δ : F.obj X) :
    (F.map f).hom δ = d • δ := by
  apply ((η.app X).toLinearEquiv).injective
  rw [map_zsmul]
  exact (congrArg (fun φ => φ.hom δ) (η.hom.naturality f)).trans (h _)

/-- An endomorphism of an object isomorphic to `Y` acts as that of `Y` to which it corresponds. -/
theorem map_eq_zsmul_of_iso {C : Type*} [Category C] {F : C ⥤ ModuleCat.{0} ℤ} {X Y : C} (u : X ≅ Y)
    {f : Y ⟶ Y} {g : X ⟶ X} (hg : g ≫ u.hom = u.hom ≫ f) {d : ℤ}
    (h : ∀ α, (F.map f).hom α = d • α) (γ : F.obj X) : (F.map g).hom γ = d • γ := by
  apply ((F.mapIso u).toLinearEquiv).injective
  rw [map_zsmul]
  have h1 : F.map g ≫ F.map u.hom = F.map u.hom ≫ F.map f := by
    rw [← F.map_comp, hg, F.map_comp]
  exact (congrArg (fun φ => φ.hom γ) h1).trans (h _)

/-- The map of relative homology that a map of pairs induces depends only on its values. -/
theorem map_eq_of_eqOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    {A B : Set X} {A' B' : Set Y} (h : B ⊆ A) (h' : B' ⊆ A') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A A') (hB' : Set.MapsTo g B B')
    (hfg : Set.EqOn f g A) (k : ℕ) :
    relativeHomology.map ℤ f h h' hA hB k = relativeHomology.map ℤ g h h' hA' hB' k := by
  have e : restrictPair f hA = restrictPair g hA' :=
    ContinuousMap.ext fun x => Subtype.ext (hfg x.2)
  refine congrArg (HomologicalComplex.homologyMap · k) (relativeChainComplex_hom_ext ℤ h ?_)
  rw [toRelativeChainComplex_relativeChainMap, toRelativeChainComplex_relativeChainMap, e]

variable {n : ℕ} {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
  {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} (D : LocalDegreeData f x)

/-- The set `V` is a neighbourhood of `f x`. -/
theorem target_mem_nhds : D.target ∈ 𝓝 (f x) :=
  D.isOpen_target.mem_nhds (D.mapsTo D.mem_source)

/-- The local degree is one. -/
theorem hasLocalDegree_localDegree : D.HasLocalDegree D.localDegree :=
  D.exists_hasLocalDegree.choose_spec

/-- A map has one local degree only. -/
theorem hasLocalDegree_iff (d : ℤ) : D.HasLocalDegree d ↔ D.localDegree = d := by
  refine ⟨fun h => ?_, fun h => h ▸ hasLocalDegree_localDegree D⟩
  obtain ⟨e⟩ := SpherePoint.nonempty_homology_univ_addEquiv (n := n)
  obtain ⟨α, hα⟩ := (SpherePoint.bijective_map_of_isOpen x D.isOpen_source D.mem_source
    (fun _ h => h.2) (n + 1)).2 ((relativeHomology.fromAbsolute ℤ Set.univ {x}ᶜ (Set.subset_univ _)
      (n + 1)).hom (e.symm 1))
  have h1 : D.localDegree • e.symm 1 = d • e.symm 1 := by
    apply (SpherePoint.bijective_fromAbsolute (f x)).1
    rw [map_zsmul, map_zsmul]
    exact (hasLocalDegree_localDegree D α _ hα).symm.trans (h α _ hα)
  have h2 := congrArg e h1
  rw [map_zsmul, map_zsmul, e.apply_symm_apply] at h2
  simpa using h2

/-- On a smaller neighbourhood `W` the two maps of the definition compose to the map of pairs
`(W, W ∖ x) → (Sⁿ⁺¹, Sⁿ⁺¹ ∖ f(x))`. -/
theorem map_map_map {W : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)} (hW : W ⊆ D.source)
    (β : relativeHomology ℤ W (W \ {x}) Set.sdiff_subset (n + 1)) :
    (relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset (Set.subset_univ {f x}ᶜ)
      (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom
        ((relativeHomology.map ℤ f Set.sdiff_subset Set.sdiff_subset D.mapsTo D.mapsTo_sdiff
          (n + 1)).hom
            ((relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset Set.sdiff_subset hW
              (Set.sdiff_subset_sdiff_left hW) (n + 1)).hom β)) =
      (relativeHomology.map ℤ f Set.sdiff_subset (Set.subset_univ {f x}ᶜ) (Set.mapsTo_univ _ _)
        (fun _ h => (D.mapsTo_sdiff (Set.sdiff_subset_sdiff_left hW h)).2) (n + 1)).hom β := by
  have h1 := relativeHomology.map_comp ℤ (ContinuousMap.id _) f (Set.sdiff_subset : W \ {x} ⊆ W)
    Set.sdiff_subset Set.sdiff_subset hW (Set.sdiff_subset_sdiff_left hW) D.mapsTo D.mapsTo_sdiff
    (n + 1)
  have h2 := relativeHomology.map_comp ℤ (f.comp (ContinuousMap.id _)) (ContinuousMap.id _)
    (Set.sdiff_subset : W \ {x} ⊆ W) Set.sdiff_subset (Set.subset_univ {f x}ᶜ)
    (D.mapsTo.comp hW) (D.mapsTo_sdiff.comp (Set.sdiff_subset_sdiff_left hW))
    (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)
  rw [h1] at h2
  exact (congrArg (fun φ => φ.hom β) h2).symm

/-- The local degree read on a smaller open neighbourhood `W` of `x` and without the neighbourhood
of `f x`. -/
theorem hasLocalDegree_iff_of_subset {W : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (hW : IsOpen W) (hx : x ∈ W) (hWD : W ⊆ D.source)
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} (hy : f x = y)
    (hf : Set.MapsTo f (W \ {x}) {y}ᶜ) (d : ℤ) :
    D.HasLocalDegree d ↔ ∀ (β : relativeHomology ℤ W (W \ {x}) Set.sdiff_subset (n + 1))
      (γ : (singularChainComplexB ℤ
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)),
      (relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset (Set.subset_univ {x}ᶜ)
        (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom β =
          (relativeHomology.fromAbsolute ℤ Set.univ {x}ᶜ (Set.subset_univ _) (n + 1)).hom γ →
      (relativeHomology.map ℤ f Set.sdiff_subset (Set.subset_univ {y}ᶜ) (Set.mapsTo_univ _ _) hf
        (n + 1)).hom β =
        d • (relativeHomology.fromAbsolute ℤ Set.univ {y}ᶜ (Set.subset_univ _) (n + 1)).hom γ := by
  subst hy
  have hU (β : relativeHomology ℤ W (W \ {x}) Set.sdiff_subset (n + 1)) :
      (relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset (Set.subset_univ {x}ᶜ)
        (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom
          ((relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset Set.sdiff_subset hWD
            (Set.sdiff_subset_sdiff_left hWD) (n + 1)).hom β) =
      (relativeHomology.map ℤ (ContinuousMap.id _) Set.sdiff_subset (Set.subset_univ {x}ᶜ)
        (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1)).hom β :=
    (congrArg (fun φ => φ.hom β) (relativeHomology.map_comp ℤ (ContinuousMap.id _)
      (ContinuousMap.id _) Set.sdiff_subset Set.sdiff_subset (Set.subset_univ {x}ᶜ) hWD
      (Set.sdiff_subset_sdiff_left hWD) (Set.mapsTo_univ _ _) (fun _ h => h.2) (n + 1))).symm
  refine ⟨fun h β γ hβ => (map_map_map D hWD β).symm.trans (h _ γ ((hU β).trans hβ)),
    fun h α γ hα => ?_⟩
  obtain ⟨β, hβ⟩ := (SpherePoint.bijective_map_of_isOpen x hW hx (fun _ h => h.2) (n + 1)).2
    ((relativeHomology.fromAbsolute ℤ Set.univ {x}ᶜ (Set.subset_univ _) (n + 1)).hom γ)
  rw [← (SpherePoint.bijective_map_of_isOpen x D.isOpen_source D.mem_source
    (fun _ h => h.2) (n + 1)).1 (((hU β).trans hβ).trans hα.symm), map_map_map D hWD β]
  exact h β γ hβ

/-- The local degree depends only on the map near the point. -/
theorem localDegree_congr (E : LocalDegreeData g x)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)} (hW : IsOpen W) (hx : x ∈ W)
    (hfg : Set.EqOn f g W) : D.localDegree = E.localDegree := by
  have hO : IsOpen (W ∩ (D.source ∩ E.source)) :=
    hW.inter (D.isOpen_source.inter E.isOpen_source)
  have hfW : Set.EqOn f g (W ∩ (D.source ∩ E.source)) := hfg.mono Set.inter_subset_left
  have hg : Set.MapsTo g ((W ∩ (D.source ∩ E.source)) \ {x}) {g x}ᶜ :=
    fun y hy => (E.mapsTo_sdiff ⟨hy.1.2.2, hy.2⟩).2
  have hf : Set.MapsTo f ((W ∩ (D.source ∩ E.source)) \ {x}) {g x}ᶜ :=
    fun y hy => by rw [hfW hy.1]; exact hg hy
  have h1 := (hasLocalDegree_iff_of_subset D hO ⟨hx, D.mem_source, E.mem_source⟩
    (fun _ h => h.2.1) (hfg hx) hf _).1 (hasLocalDegree_localDegree D)
  rw [map_eq_of_eqOn Set.sdiff_subset (Set.subset_univ _) (Set.mapsTo_univ _ _) hf
    (Set.mapsTo_univ _ _) hg hfW] at h1
  exact ((hasLocalDegree_iff E _).1 ((hasLocalDegree_iff_of_subset E hO
    ⟨hx, D.mem_source, E.mem_source⟩ (fun _ h => h.2.2) rfl hg _).2 h1)).symm

/-- In particular it does not depend on the neighbourhoods in which it is taken. -/
theorem localDegree_eq (E : LocalDegreeData f x) : D.localDegree = E.localDegree :=
  localDegree_congr D E isOpen_univ trivial fun _ _ => rfl

/-- A map acts as the multiplication by its degree also on the homology of the whole sphere, taken
as a subspace of itself. -/
theorem homologyMap_univ (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (γ : (singularChainComplexB ℤ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).homology (n + 1)) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ
      (restrictPair f (Set.mapsTo_univ f Set.univ))) (n + 1)).hom γ = sphereDegree f • γ :=
  map_eq_zsmul_of_iso
    (F := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
    (TopCat.isoOfHomeo
      (X := TopCat.of (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)))
      (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (Homeomorph.Set.univ _)) rfl
    (map_eq_zsmul_of_natIso ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso) _
      (SphereDegreeSanity.isSphereDegree_sphereDegree f)) γ

/-- If `x` is the only point that goes to `f x`, the local degree at `x` is the degree. -/
theorem localDegree_eq_sphereDegree (h : ∀ y, f y = f x → y = x) :
    D.localDegree = sphereDegree f := by
  refine (hasLocalDegree_iff D _).1 fun α γ hα => ?_
  have hf : Set.MapsTo f {x}ᶜ {f x}ᶜ := fun y hy hfy => hy (h y hfy)
  rw [relativeHomology.map_map_eq_map_map ℤ f (ContinuousMap.id _) (ContinuousMap.id _) f rfl
    Set.sdiff_subset Set.sdiff_subset (Set.subset_univ {x}ᶜ) (Set.subset_univ {f x}ᶜ) D.mapsTo
    D.mapsTo_sdiff (Set.mapsTo_univ _ _) (fun _ h => h.2) (Set.mapsTo_univ _ _) (fun _ h => h.2)
    (Set.mapsTo_univ _ _) hf (n + 1) α, hα, ← map_zsmul, ← homologyMap_univ]
  exact congrArg (fun φ => φ.hom γ) (relativeHomology.fromAbsolute_naturality ℤ f
    (Set.subset_univ {x}ᶜ) (Set.subset_univ {f x}ᶜ) (Set.mapsTo_univ _ _) hf (n + 1))

/-- A constant map has no local degree: a point of the sphere is not isolated. -/
theorem isEmpty_localDegreeData_const (c x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    IsEmpty (LocalDegreeData (ContinuousMap.const _ c) x) := by
  refine ⟨fun D => ?_⟩
  have := EuclideanSpace.pathConnectedSpace_sphere n
  have hx : x ≠ -x := by
    intro h
    have h1 : (2 : ℝ) • x.1 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val h)
    exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero_iff_right two_ne_zero).1 h1)
  have : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := ⟨x, -x, hx⟩
  obtain ⟨y, hy, hyD⟩ := ((inferInstance : (𝓝[≠] x).NeBot).nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (D.isOpen_source.mem_nhds D.mem_source))))
  exact hy (D.eq_of_apply_eq y hyD rfl)

/-- The identity has the local degree `1` at every point. -/
theorem exists_localDegree_id (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    ∃ D : LocalDegreeData (ContinuousMap.id _) x, D.localDegree = 1 := by
  refine ⟨⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, trivial, Set.mapsTo_univ _ _,
    fun _ _ h => h⟩, ?_⟩
  rw [localDegree_eq_sphereDegree _ fun _ h => h, SphereDegreeSanity.sphereDegree_id]

/-- The squaring map of a sphere of dimension at least two has the local degree `2` at the pole, the
only point that goes to the pole. -/
theorem localDegree_squareMap
    (D : LocalDegreeData (SphereSquare.squareMap (n + 1)) (SphereSquare.pole (n + 1))) :
    D.localDegree = 2 := by
  rw [localDegree_eq_sphereDegree D fun y hy => ?_, SphereDegreeSanity.sphereDegree_squareMap]
  rw [(SphereSquare.squareMap_eq_pole_iff n _).2 rfl] at hy
  exact (SphereSquare.squareMap_eq_pole_iff n y).1 hy

/-- The conjugation of the circle, identified with the unit circle of the complex plane, has the
local degree `-1` at every point. -/
theorem localDegree_conj (h : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (D : LocalDegreeData (n := 0) ((h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp
      ((⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle)).comp
        (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)))) x) :
    D.localDegree = -1 := by
  rw [localDegree_eq_sphereDegree D fun y hy => ?_, SphereDegreeSanity.sphereDegree_conj_circle,
    Circle.mapDegree_inv]
  exact h.symm.injective (inv_injective (h.injective hy))

/-- The map that folds the sphere `Sⁿ⁺¹` onto the hemisphere where the first coordinate is not
negative: it takes the absolute value of this coordinate. -/
noncomputable def fold (n : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) where
  toFun p := ⟨WithLp.toLp 2 fun i => if i = 0 then |p.1 i| else p.1 i, by
    have hp := p.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hp ⊢
    refine Eq.trans (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)) hp
    show ‖if i = 0 then |p.1 i| else p.1 i‖ ^ 2 = _
    split_ifs <;> simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have hi : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 => p.1 i := by
      fun_prop
    split_ifs
    · exact hi.abs
    · exact hi

/-- The folding map is not surjective, so its degree is `0`. -/
theorem sphereDegree_fold : sphereDegree (fold n) = 0 := by
  refine SphereDegreeSanity.sphereDegree_eq_zero_of_notMem_range _
    (x := ⟨EuclideanSpace.single 0 (-1), by simp⟩) ?_
  rintro ⟨p, hp⟩
  have h0 : |p.1 0| = -1 := by
    have := congrArg (fun q => q.1 0) hp
    simpa [fold] using this
  linarith [abs_nonneg (p.1 0)]

/-- But at a point of the open hemisphere, near which it is the identity, its local degree is
`1`. -/
theorem exists_localDegree_fold {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}
    (hx : 0 < x.1 0) : ∃ D : LocalDegreeData (fold n) x, D.localDegree = 1 := by
  have hO : IsOpen {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 | 0 < p.1 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have hE : Set.EqOn (fold n) (ContinuousMap.id _) {p | 0 < p.1 0} := by
    intro p hp
    refine Subtype.ext (PiLp.ext fun i => ?_)
    show (if i = 0 then |p.1 i| else p.1 i) = p.1 i
    split_ifs with hi
    · rw [hi, abs_of_pos hp]
    · rfl
  let D : LocalDegreeData (fold n) x := ⟨{p | 0 < p.1 0}, Set.univ, hO, isOpen_univ, hx,
    Set.mapsTo_univ _ _, fun y hy h => by rwa [hE hy, hE hx] at h⟩
  obtain ⟨E, hE1⟩ := exists_localDegree_id x
  exact ⟨D, (localDegree_congr D E hO hx hE).trans hE1⟩

end Published3.LocalDegreeSanity
