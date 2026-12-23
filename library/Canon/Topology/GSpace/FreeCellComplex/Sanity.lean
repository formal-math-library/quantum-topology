import Canon.Topology.GSpace.FreeCellComplex
import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Canon.Lemmas.Topology.GSpace.ActionCells
import Canon.Models.TranslationLine
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Tests for free `G`-cell complexes

The tests give the formulation of `TopGSpace.IsFreeCellComplex` by classes of maps (the map from
the empty `G`-space is a transfinite composition of pushouts of coproducts of free cells), prove
that the action of `G` on a free `G`-cell complex is free, and give examples: the empty
`G`-space, the orbit `G × D⁰`, the group acting on itself by left multiplication, and the real
line on which the integers act by translations.  A non-empty space with the trivial action of a
non-trivial group is not a free `G`-cell complex.  Over a discrete group the cells are the
copowers `∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`.
-/

namespace TopGSpace

universe u

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty TopCat

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### The formulation by classes of maps -/

/-- A `G`-space is a free `G`-cell complex exactly when the map from the empty `G`-space to it
is a transfinite composition of pushouts of coproducts of free cells `G × ∂Dⁿ ⟶ G × Dⁿ`. -/
theorem isFreeCellComplex_iff_transfiniteCompositions (X : TopGSpace G) :
    IsFreeCellComplex G X ↔
      (coproducts.{u} (ofHoms fun n : ℕ =>
        (translation G).map (diskBoundaryInclusion.{u} n))).pushouts.transfiniteCompositions.{u}
          (emptyHom G X) :=
  exists_relativeCellComplex_iff _ _

/-- The empty `G`-space has no point. -/
instance isEmpty_empty : IsEmpty (empty G).obj.V :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The `G`-space `G × X` has the points of `G × X`, with the product topology, and `g` sends
`(h, x)` to `(g h, x)`. -/
theorem translation_obj_ρ_apply (X : TopCat.{u}) (g h : G) (x : X) :
    (((translation G).obj X).obj.ρ g).hom ((h, x) : G × X) = ((g * h, x) : G × X) :=
  rfl

/-- The map of `G`-spaces induced by a map `f` of spaces sends `(h, x)` to `(h, f x)`. -/
theorem translation_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (h : G) (x : X) :
    ((translation G).map f).hom.hom ((h, x) : G × X) = ((h, f x) : G × Y) :=
  rfl

/-- The free cell `G × ∂Dⁿ ⟶ G × Dⁿ` is the map induced by Mathlib's inclusion of the boundary of
the disk. -/
theorem freeCell_eq_map_diskBoundaryInclusion (n : ℕ) :
    freeCell G n = (translation G).map (diskBoundaryInclusion.{u} n) :=
  rfl

/-- The free cell sends `(g, x)` to `(g, x)`: it changes neither the element of `G` nor the point
of `ℝⁿ`. -/
theorem freeCell_apply (n : ℕ) (g : G) (x : ∂𝔻 n) :
    (((freeCell G n).hom.hom ((g, x) : G × ∂𝔻 n)).1 = g) ∧
      (((freeCell G n).hom.hom ((g, x) : G × ∂𝔻 n)).2.down.1 = x.down.1) :=
  ⟨rfl, rfl⟩

/-! ### The action of a `G`-space is jointly continuous -/

/-- The additive group of the real numbers, with its usual topology, acts on the discrete real
line by translations, and every translation is continuous; but the action is not jointly
continuous, so this is not a `G`-space. -/
theorem not_actionMapContinuous_discreteLeftRegular_real :
    ¬ Action.actionMapContinuous (Multiplicative ℝ)
      (Action.discreteLeftRegular (Multiplicative ℝ)) := by
  intro h
  have h1 : Continuous fun g : Multiplicative ℝ =>
      ((Action.discreteLeftRegular (Multiplicative ℝ)).ρ g).hom (1 : Multiplicative ℝ) :=
    h.comp (Continuous.prodMk continuous_id continuous_const)
  have : PreconnectedSpace (Multiplicative ℝ) := (inferInstance : PreconnectedSpace ℝ)
  have h2 : Multiplicative.ofAdd (0 : ℝ) * 1 = Multiplicative.ofAdd (1 : ℝ) * 1 :=
    PreconnectedSpace.constant inferInstance h1
  exact zero_ne_one (α := ℝ) (Multiplicative.ofAdd.injective (mul_left_injective _ h2))

/-! ### The action on a free `G`-cell complex is free -/

omit [IsTopologicalGroup G] in
/-- `G` with the indiscrete topology, acting on itself by left multiplication, is a `G`-space. -/
theorem actionMapContinuous_indiscreteLeftRegular :
    Action.actionMapContinuous G (Action.indiscreteLeftRegular G) :=
  continuous_top

omit [IsTopologicalGroup G] in
/-- The point is a `G`-space. -/
theorem actionMapContinuous_point :
    Action.actionMapContinuous G (Action.trivial G (TopCat.of PUnit.{u + 1})) :=
  continuous_snd

open Classical in
/-- The map `G × A ⟶ G × B` induced by an injective map of spaces lifts against the map from
`G` with the indiscrete topology to the point. -/
theorem hasLiftingProperty_translation_map {A B : TopCat.{u}} (i : A ⟶ B)
    (hi : Function.Injective i) :
    HasLiftingProperty ((translation G).map i)
      (Action.indiscreteToPoint (Action.actionMapContinuous G)
        (actionMapContinuous_indiscreteLeftRegular G) (actionMapContinuous_point G)) :=
  ⟨fun {u v} sq => ⟨⟨
    { l := ObjectProperty.homMk
        ⟨TopCat.ofHom (X := TopCat.of (G × B)) (Y := TopCat.trivial.obj G)
          ⟨fun p : G × B => if h : ∃ a, i a = p.2 then
              p.1 * (show G from u.hom.hom ((1 : G), h.choose)) else p.1, continuous_top⟩,
          fun g => TopCat.ext fun p : G × B => by
            change (if h : ∃ a, i a = p.2 then
                g * p.1 * (show G from u.hom.hom ((1 : G), h.choose)) else g * p.1) =
              g * (if h : ∃ a, i a = p.2 then
                p.1 * (show G from u.hom.hom ((1 : G), h.choose)) else p.1)
            split_ifs with h
            · exact mul_assoc _ _ _
            · rfl⟩
      fac_left := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun p : G × A => by
        have h : ∃ a, i a = i p.2 := ⟨p.2, rfl⟩
        have e := Action.hom_apply_smul u p.1 ((1 : G), p.2)
        change (if h : ∃ a, i a = i p.2 then
            p.1 * (show G from u.hom.hom ((1 : G), h.choose)) else p.1) = u.hom.hom p
        rw [dif_pos h, hi h.choose_spec]
        change u.hom.hom (p.1 * 1, p.2) = p.1 * (show G from u.hom.hom ((1 : G), p.2)) at e
        rw [mul_one] at e
        exact e.symm))
      fac_right := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun _ => rfl)) }⟩⟩⟩

variable {G}

/-- The action of `G` on a free `G`-cell complex is free: no element of `G` other than `1`
fixes a point. -/
theorem IsFreeCellComplex.eq_one_of_smul_eq {X : TopGSpace G} (hX : IsFreeCellComplex G X)
    (g : G) (x : X.obj.V) (hx : (X.obj.ρ g).hom x = x) : g = 1 :=
  have := hasLiftingProperty_of_transfiniteCompositions _
    ((isFreeCellComplex_iff_transfiniteCompositions G X).1 hX)
    (Action.indiscreteToPoint (Action.actionMapContinuous G)
      (actionMapContinuous_indiscreteLeftRegular G) (actionMapContinuous_point G))
    fun _ => hasLiftingProperty_translation_map G _
      ((TopCat.mono_iff_injective _).1 inferInstance)
  Action.eq_one_of_smul_eq_of_hasLiftingProperty (actionMapContinuous_indiscreteLeftRegular G)
    (actionMapContinuous_point G) (emptyHom G X) g x hx

/-- A non-empty space on which a non-trivial group acts trivially, for instance the point, is
not a free `G`-cell complex. -/
theorem not_isFreeCellComplex_trivial [Nontrivial G] (X : TopCat.{u}) [Nonempty X] :
    ¬ IsFreeCellComplex G ⟨Action.trivial G X, continuous_snd⟩ := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h.eq_one_of_smul_eq g (Classical.arbitrary X) rfl)

/-- The point is not a free `G`-cell complex when `G` is not the trivial group. -/
theorem not_isFreeCellComplex_point [Nontrivial G] :
    ¬ IsFreeCellComplex G ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩ :=
  not_isFreeCellComplex_trivial _

/-! ### Examples -/

variable (G) in
/-- The empty `G`-space is a free `G`-cell complex, with no cell. -/
theorem isFreeCellComplex_empty : IsFreeCellComplex G (empty G) := by
  rw [isFreeCellComplex_iff_transfiniteCompositions,
    Action.hom_ext_of_isEmpty (emptyHom G (empty G)) (𝟙 _)]
  exact transfiniteCompositions_id _ _

/-- A `G`-space isomorphic to a free `G`-cell complex is a free `G`-cell complex. -/
theorem IsFreeCellComplex.of_iso {X Y : TopGSpace G} (e : X ≅ Y) (hX : IsFreeCellComplex G X) :
    IsFreeCellComplex G Y := by
  rw [isFreeCellComplex_iff_transfiniteCompositions] at hX ⊢
  exact transfiniteCompositions_of_arrow_iso _ (f := emptyHom G X) (f' := emptyHom G Y)
    (Arrow.isoMk (Iso.refl _) e (Action.hom_ext_of_isEmpty (E := empty G) _ _)) hX

variable (G)

/-- The orbit `G × D⁰`, a single free cell of dimension `0`, is a free `G`-cell complex. -/
theorem isFreeCellComplex_translation_disk_zero :
    IsFreeCellComplex G ((translation G).obj (disk.{u} 0)) := by
  rw [isFreeCellComplex_iff_transfiniteCompositions]
  have : IsEmpty ((translation G).obj (diskBoundary.{u} 0)).obj.V :=
    inferInstanceAs (IsEmpty (G × diskBoundary.{u} 0))
  exact transfiniteCompositions_of_arrow_iso _
    (Arrow.isoMk (Action.isoOfIsEmpty ((translation G).obj (diskBoundary.{u} 0)) (empty G))
      (Iso.refl _) (Action.hom_ext_of_isEmpty (E := (translation G).obj (diskBoundary.{u} 0)) _ _))
    (transfiniteCompositions_pushouts_coproducts_cell
      (fun n : ℕ => (translation G).map (diskBoundaryInclusion.{u} n)) 0)

/-- The group `G`, with its topology, acting on itself by left multiplication, is a free
`G`-cell complex: it is the orbit `G × D⁰`. -/
theorem isFreeCellComplex_topLeftRegular :
    IsFreeCellComplex G ⟨Action.topLeftRegular G,
      (continuous_mul : Continuous fun p : G × G => p.1 * p.2)⟩ :=
  letI : Unique (disk.{u} 0) := uniqueOfSubsingleton (Classical.arbitrary _)
  (isFreeCellComplex_translation_disk_zero G).of_iso
    (ObjectProperty.isoMk _ (Action.mkIso
      (TopCat.isoOfHomeo (X := TopCat.of (G × disk.{u} 0)) (Y := TopCat.of G)
        (Homeomorph.prodUnique G (disk.{u} 0))) fun _ => rfl))

/-! ### Discrete groups -/

section Discrete

variable [DiscreteTopology G]

omit [IsTopologicalGroup G] in
/-- Over a discrete group every action by continuous maps is jointly continuous. -/
theorem actionMapContinuous_of_discrete (X : Action TopCat.{u} G) :
    Action.actionMapContinuous G X :=
  continuous_prod_of_discrete_left.2 fun g => (X.ρ g).hom.continuous

omit [IsTopologicalGroup G] in
/-- Over a discrete group, the inclusion of `G`-spaces into spaces with an action of `G` by
continuous maps is an equivalence. -/
instance isEquivalence_ι : (Action.actionMapContinuous G).ι.IsEquivalence where
  essSurj := ⟨fun X => ⟨⟨X, actionMapContinuous_of_discrete G X⟩, ⟨Iso.refl _⟩⟩⟩

/-- Over a discrete group, the `G`-space `G × X` is the copower of `X` by `G`. -/
noncomputable def translationIsoCopower (X : TopCat.{u}) :
    ((translation G).obj X).obj ≅ Action.copower (G := G) G X :=
  Action.mkIso (TopCat.isoOfHomeo (X := TopCat.of (G × X)) (Y := TopCat.of (Σ _ : G, X))
      (Homeomorph.prodSigmaOfDiscrete G X) ≪≫
      (TopCat.sigmaIsoSigma fun _ : G => X).symm) fun g => TopCat.ext fun p : G × X => by
    change (TopCat.sigmaIsoSigma fun _ : G => X).inv ⟨g * p.1, p.2⟩ =
      (Sigma.desc fun s => Sigma.ι (fun _ : G => X) (g • s))
        ((TopCat.sigmaIsoSigma fun _ : G => X).inv ⟨p.1, p.2⟩)
    rw [TopCat.sigmaIsoSigma_inv_apply, TopCat.sigmaIsoSigma_inv_apply]
    exact (ConcreteCategory.congr_hom
      (Sigma.ι_desc (fun s => Sigma.ι (fun _ : G => X) (g • s)) p.1) p.2).symm

/-- Over a discrete group, the map `G × X ⟶ G × Y` induced by a map of spaces is the map of
copowers: in particular the free cell `G × ∂Dⁿ ⟶ G × Dⁿ` is the copower
`∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`. -/
noncomputable def translationMapIsoCopowerMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Arrow.mk ((Action.actionMapContinuous G).ι.map ((translation G).map f)) ≅
      Arrow.mk (Action.copowerMap (G := G) G f) :=
  Arrow.isoMk (translationIsoCopower G X) (translationIsoCopower G Y)
    (Action.hom_ext _ _ (TopCat.ext fun p : G × X => by
      change (Limits.Sigma.map fun _ : G => f)
          ((TopCat.sigmaIsoSigma fun _ : G => X).inv ⟨p.1, p.2⟩) =
        (TopCat.sigmaIsoSigma fun _ : G => Y).inv ⟨p.1, f p.2⟩
      rw [TopCat.sigmaIsoSigma_inv_apply, TopCat.sigmaIsoSigma_inv_apply]
      exact ConcreteCategory.congr_hom (Limits.Sigma.ι_map (fun _ : G => f) p.1) p.2))

variable {G}

/-- Over a discrete group, a free `G`-cell complex is built from the copowers
`∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`. -/
theorem IsFreeCellComplex.exists_copowerCells {X : TopGSpace G} (hX : IsFreeCellComplex G X) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
      Nonempty (RelativeCellComplex.{u}
        (fun (_ : J) (n : ℕ) => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
        (initial.to X.obj)) := by
  have h := transfiniteCompositions_pushouts_coproducts_map.{u} _
    (fun n : ℕ => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
    (Action.actionMapContinuous G).ι id (fun n => translationMapIsoCopowerMap G _) _
    ((isFreeCellComplex_iff_transfiniteCompositions G X).1 hX)
  have h' := transfiniteCompositions_of_arrow_iso _ (f' := initial.to X.obj) (Arrow.isoMk
    ((Action.isInitialOfIsEmpty (empty G).obj).uniqueUpToIso initialIsInitial) (Iso.refl _)
    ((Action.isInitialOfIsEmpty (empty G).obj).hom_ext _ _)) h
  exact (exists_relativeCellComplex_iff _ _).2 h'

/-- Over a discrete group, a space with an action that is built from the copowers
`∐_G ∂Dⁿ ⟶ ∐_G Dⁿ` is a free `G`-cell complex. -/
theorem isFreeCellComplex_of_copowerCells {X : Action TopCat.{u} G}
    (c : ∃ (J : Type u) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
      Nonempty (RelativeCellComplex.{u}
        (fun (_ : J) (n : ℕ) => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
        (initial.to X))) :
    IsFreeCellComplex G ⟨X, actionMapContinuous_of_discrete G X⟩ := by
  rw [isFreeCellComplex_iff_transfiniteCompositions]
  let e := (Action.actionMapContinuous G).ι.asEquivalence
  have h := transfiniteCompositions_pushouts_coproducts_map.{u}
    (fun n : ℕ => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
    (fun n : ℕ => (translation G).map (diskBoundaryInclusion.{u} n)) e.inverse id
    (fun n => (e.inverse.mapArrow.mapIso (translationMapIsoCopowerMap G _).symm) ≪≫
      Arrow.isoMk (e.unitIso.symm.app _) (e.unitIso.symm.app _)
        (e.unitIso.inv.naturality ((translation G).map (diskBoundaryInclusion.{u} n))).symm)
    (initial.to X) ((exists_relativeCellComplex_iff _ _).1 c)
  have h₀ : IsEmpty (⊥_ (Action TopCat.{u} G)).V :=
    Function.isEmpty ((initialIsInitial.uniqueUpToIso
      (Action.isInitialOfIsEmpty (empty G).obj)).hom.hom : (⊥_ (Action TopCat.{u} G)).V → _)
  have : IsEmpty (e.inverse.obj (⊥_ (Action TopCat.{u} G))).obj.V :=
    @Function.isEmpty _ _ h₀ ((e.counitIso.hom.app (⊥_ (Action TopCat.{u} G))).hom :
      (e.inverse.obj (⊥_ (Action TopCat.{u} G))).obj.V → (⊥_ (Action TopCat.{u} G)).V)
  exact transfiniteCompositions_of_arrow_iso _ (Arrow.isoMk
    (Action.isoOfIsEmpty (e.inverse.obj (⊥_ (Action TopCat.{u} G))) (empty G))
    (e.unitIso.symm.app ⟨X, actionMapContinuous_of_discrete G X⟩)
    (Action.hom_ext_of_isEmpty (E := e.inverse.obj (⊥_ (Action TopCat.{u} G))) _ _)) h

/-- Over a discrete group, a space with an action of `G` by continuous maps is a free `G`-cell
complex exactly when it is built from the copowers `∐_G ∂Dⁿ ⟶ ∐_G Dⁿ`. -/
theorem isFreeCellComplex_iff_exists_copowerCells (X : Action TopCat.{u} G) :
    IsFreeCellComplex G ⟨X, actionMapContinuous_of_discrete G X⟩ ↔
      ∃ (J : Type u) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
      Nonempty (RelativeCellComplex.{u}
        (fun (_ : J) (n : ℕ) => Action.copowerMap (G := G) G (diskBoundaryInclusion.{u} n))
        (initial.to X)) :=
  ⟨fun h => h.exists_copowerCells, isFreeCellComplex_of_copowerCells⟩

end Discrete

/-- The real line, on which the integer `n` acts by the translation `t ↦ n + t`, is a free
`ℤ`-cell complex: a free orbit of vertices `ℤ × D⁰`, the integers, and a free orbit of edges
`ℤ × D¹`, the intervals between consecutive integers. -/
theorem isFreeCellComplex_realLine :
    IsFreeCellComplex (Multiplicative ℤ) ⟨Models.TranslationLine.realLine,
      actionMapContinuous_of_discrete _ _⟩ :=
  (isFreeCellComplex_of_copowerCells (X := Models.TranslationLine.line)
    ⟨ULift.{0} (Fin 3), inferInstance, inferInstance, Models.TranslationLine.succOrderULift 3,
      inferInstance, ⟨Models.TranslationLine.cells⟩⟩).of_iso
    (ObjectProperty.isoMk _ (Action.mkIso
      (TopCat.isoOfHomeo Models.TranslationLine.lineHomeomorph)
      fun g => Models.TranslationLine.lineToReal.comm g))

end TopGSpace
