import Canon.Lemmas.Checks.SkeinCategory.Laws
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Square
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.FullTwistTube
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkein
import Canon.Published3.RibbonGraph.IsotopyCategory

/-!
# Tests for the category of isotopy classes of ribbon graphs

* Over every oriented surface: the objects are the finite sets of framed, coloured and directed
  points; isotopic ribbon graphs give one morphism, whether a motion of space or a smooth family
  joins them; composites are the classes of stacks, identities those of vertical ribbons; over a
  Hausdorff surface every morphism is the class of one ribbon graph.
* Values on ribbon graphs that respect isotopies, stacks and vertical ribbons extend to a functor,
  over a Hausdorff surface to only one.  So a morphism determines the colours of its coupons.
* Two neighbours: the category of ribbon diagrams, in which only motions of space count as
  isotopies, maps to the linear combinations of isotopy classes; these classes map to the skein
  category, for colours in a linear ribbon category.
* Examples over the open square and the plane: sliding the ribbon between two coupons along their
  bases does not change the morphism, although no motion of space does it; coupons with different
  colours on a strand are different morphisms; a vertical ribbon is the identity; if its framing
  makes a full turn it is not, for a colour with a twist.
-/

namespace Published3.RibbonIsotopyCatSanity

open CategoryTheory MonoidalCategory RibbonGraphB RibbonIsotopyCat
open TopologicalSpace (Opens)
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped Manifold ContDiff

universe w v u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-! ### Objects, composites and identities -/

/-- The objects are the finite sets of framed, coloured and directed points of the surface. -/
theorem of_bijective :
    Function.Bijective (of : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → RibbonIsotopyCat U C) :=
  ⟨fun _ _ h => congrArg (fun A : Quotient (ribbonIsotopyRel U C) => A.as) h, fun A => ⟨A.as, rfl⟩⟩

/-- Ribbon graphs that a motion of space carries onto each other give one morphism, and so do ribbon
graphs that a smooth family of ribbon graphs joins. -/
theorem mk_eq_mk_of_isotopic {F G : SurfaceDiagram U X Y}
    (h : F.Isomorphic G ∨ IsDeformationStep F G) : mk F = mk G :=
  CategoryTheory.Quotient.sound _ (stackRel_iso h)

/-- Composites are stacks. -/
theorem mk_comp_mk {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z}
    (h : F.IsStack G H) : mk F ≫ mk G = mk H :=
  ((Quotient.functor (ribbonIsotopyRel U C)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (stackRel_stack h))

/-- Identities are vertical ribbons. -/
theorem mk_eq_id {E : SurfaceDiagram U X X} (h : E.IsVertical) : mk E = 𝟙 (of X) :=
  (CategoryTheory.Quotient.sound _ (stackRel_unit h)).trans
    ((Quotient.functor (ribbonIsotopyRel U C)).map_id _)

variable (U C) in
/-- Ribbon graphs over the surface with their isotopies, stacks and vertical ribbons. -/
abbrev system : StackSystem where
  Obj := SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C
  Dia := fun X Y => SurfaceDiagram U X Y
  Iso := fun F G => F.Isomorphic G ∨ IsDeformationStep F G
  IsStack := SurfaceDiagram.IsStack
  IsUnit := SurfaceDiagram.IsVertical

/-- Over a Hausdorff surface every morphism is the class of one ribbon graph. -/
theorem exists_mk_eq [T2Space M] (f : of X ⟶ of Y) : ∃ F : SurfaceDiagram U X Y, mk F = f := by
  have hL := Checks.SkeinCategory.surfaceSystem_laws U C
  obtain ⟨F, hF⟩ := StackSystem.exists_eq_homMk (S := system U C) hL.exists_isStack
    hL.exists_isUnit f
  exact ⟨F, hF.symm⟩

/-! ### Functors -/

/-- **The universal property.**  Values on ribbon graphs that respect isotopies, stacks and vertical
ribbons extend to a functor. -/
theorem exists_functor {𝒟 : Type*} [Category 𝒟] (o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → 𝒟)
    (c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y → (o X ⟶ o Y))
    (hi : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F G : SurfaceDiagram U X Y},
      F.Isomorphic G ∨ IsDeformationStep F G → c F = c G)
    (hs : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X Y}
      {G : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z}, F.IsStack G H → c F ≫ c G = c H)
    (hv : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X},
      E.IsVertical → c E = 𝟙 (o X)) :
    ∃ (Φ : RibbonIsotopyCat U C ⥤ 𝒟) (h : ∀ X, Φ.obj (of X) = o X),
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y),
        Φ.map (mk F) = eqToHom (h X) ≫ c F ≫ eqToHom (h Y).symm := by
  refine ⟨StackSystem.lift (S := system U C) o c hi hs hv, fun _ => rfl, fun {X Y} F => ?_⟩
  refine (StackSystem.lift_map_homMk (S := system U C) o c hi hs hv F).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over a Hausdorff surface functors with the same values on ribbon graphs are equal. -/
theorem functor_ext [T2Space M] {𝒟 : Type*} [Category 𝒟] {Φ Ψ : RibbonIsotopyCat U C ⥤ 𝒟}
    (h : ∀ X, Φ.obj (of X) = Ψ.obj (of X))
    (h' : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y),
      Φ.map (mk F) = eqToHom (h X) ≫ Ψ.map (mk F) ≫ eqToHom (h Y).symm) : Φ = Ψ := by
  refine CategoryTheory.Functor.ext (fun A => h A.as) fun A B f => ?_
  obtain ⟨F, rfl⟩ := exists_mk_eq (X := A.as) (Y := B.as) f
  exact h' F

/-- On every surface the colours of the coupons can be read off from the morphism. -/
theorem couponColours_eq_of_mk_eq {F G : SurfaceDiagram U X Y} (h : mk F = mk G) :
    Prod.snd '' F.figure.2 = Prod.snd '' G.figure.2 := by
  -- the functor that unites a given set of colours with those of the coupons
  let c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y →
      (SingleObj.star (Function.End (Set (Arrow C))) ⟶ SingleObj.star _) :=
    fun F => fun s : Set (Arrow C) => s ∪ Prod.snd '' F.figure.2
  have hi : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F G : SurfaceDiagram U X Y},
      F.Isomorphic G ∨ IsDeformationStep F G → c F = c G := by
    intro X Y F G r
    have hd : ∀ S : SurfaceDiagram U X Y, Prod.snd '' S.figure.2 =
        Set.range fun c => Arrow.mk (S.colouring.coupon c) := fun S => (Set.range_comp _ _).symm
    have e : Prod.snd '' F.figure.2 = Prod.snd '' G.figure.2 := by
      rcases r with r | ⟨γ, ν, κ, -, -, -, h1⟩
      · exact r.coupon_colours_eq
      · rw [hd, hd]
        exact (congrArg (fun d : FurtherNotions.RibbonGraphB.SurfaceDiagram.Data C M =>
          Set.range fun c => Arrow.mk (d.2.1.coupon c)) h1).symm
    show (fun s : Set (Arrow C) => s ∪ Prod.snd '' F.figure.2) = _
    rw [e]
  have hs : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X Y}
      {G : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z}, F.IsStack G H → c F ≫ c G = c H := by
    intro X Y Z F G H r
    have e : Prod.snd '' H.figure.2 = Prod.snd '' F.figure.2 ∪ Prod.snd '' G.figure.2 := by
      rw [r.2, Set.image_union]
      simp only [SurfaceFigure.mapSpace, Set.image_image]
    funext s
    show (s ∪ Prod.snd '' F.figure.2) ∪ Prod.snd '' G.figure.2 = s ∪ Prod.snd '' H.figure.2
    rw [e, Set.union_assoc]
  have hv : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X},
      E.IsVertical → c E = 𝟙 _ := by
    intro X E r
    have r' : E.figure = X.cylinder := r
    funext s
    show s ∪ Prod.snd '' E.figure.2 = s
    rw [r']
    simp [SurfaceBoundary.cylinder]
  obtain ⟨Φ, hΦ, hF⟩ := exists_functor (U := U) (fun _ => SingleObj.star _) c hi hs hv
  have h2 := congrArg Φ.map h
  rw [hF, hF] at h2
  have h3 : c F = c G := by simpa using h2
  simpa [c] using congrFun h3 ∅

/-- The category of ribbon diagrams, in which only motions of space count as isotopies, maps to the
linear combinations of isotopy classes. -/
theorem exists_functor_surfaceRibbonCat (k : Type w) [CommRing k] :
    ∃ (Φ : SurfaceRibbonCat k U C ⥤ Free k (RibbonIsotopyCat U C))
      (h : ∀ X, Φ.obj (SurfaceRibbonCat.of k X) = Free.of k (of X)),
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y), Φ.map (F.toHom k) =
        eqToHom (h X) ≫ (Free.embedding k (RibbonIsotopyCat U C)).map (mk F) ≫
          eqToHom (h Y).symm := by
  let Ψ := StackSystem.lift (S := surfaceSystem U C) (𝒟 := RibbonIsotopyCat U C) of
    (fun F => mk F) (fun h => mk_eq_mk_of_isotopic (.inl h)) mk_comp_mk mk_eq_id
  refine ⟨freeFunctor k Ψ, fun _ => rfl, fun {X Y} F => ?_⟩
  refine (freeFunctor_map_embedding k Ψ ((surfaceSystem U C).homMk F)).trans ?_
  rw [StackSystem.lift_map_homMk]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A surface in a larger one gives a functor. -/
theorem exists_inclusion {V : Opens M} (hUV : U ≤ V) :
    ∃ (Φ : RibbonIsotopyCat U C ⥤ RibbonIsotopyCat V C)
      (h : ∀ X, Φ.obj (of X) = of (X.inclusion hUV)),
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y),
        Φ.map (mk F) = eqToHom (h X) ≫ mk (F.inclusion hUV) ≫ eqToHom (h Y).symm := by
  refine exists_functor _ (fun F => mk (F.inclusion hUV)) (fun h => mk_eq_mk_of_isotopic ?_)
    (fun h => mk_comp_mk (h.inclusion hUV)) (fun h => mk_eq_id (h.inclusion hUV))
  refine h.imp (fun h => h.inclusion hUV) fun ⟨γ, ν, κ, hs, hS, h0, h1⟩ => ?_
  exact ⟨γ, ν, κ, hs, fun t ht => (hS t ht).elim fun S hS => ⟨S.inclusion hUV, hS⟩, h0, h1⟩

section Skein

variable (k : Type w) [CommRing k] [BraidedCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The skein category is a quotient of the linear combinations of isotopy classes: isotopic ribbon
graphs give one morphism of the skein category. -/
theorem exists_functor_skeinCat [T2Space M] (hθ : TensorCat.IsRibbon θ) :
    ∃ (Φ : RibbonIsotopyCat U C ⥤ SkeinCat k θ U) (h : ∀ X, Φ.obj (of X) = SkeinCat.obj k θ X),
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y),
        Φ.map (mk F) = eqToHom (h X) ≫ SkeinCat.homMk k θ F ≫ eqToHom (h Y).symm :=
  exists_functor _ (fun F => SkeinCat.homMk k θ F)
    (fun h => h.elim (SkeinCat.homMk_eq_of_isomorphic k θ)
      (FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep k hθ))
    (SkeinCat.homMk_comp_homMk k θ) (SkeinCat.homMk_eq_id k θ)

/-- A full turn of the framing of a vertical ribbon is not the identity, if the twist of the colour is
not. -/
theorem mk_fullTwist_ne_id (hθ : TensorCat.IsRibbon θ) {V : C} (hV : θ.hom.app V ≠ 𝟙 V) :
    mk (Diagram.fullTwist V true).toSurface ≠ 𝟙 _ := by
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have hle : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)) := fun _ _ => trivial
  obtain ⟨Φ, hΦ, hF⟩ := exists_inclusion (C := C) hle
  obtain ⟨Ψ, hΨ, hG⟩ := exists_functor_skeinCat ℤ hθ (U := (⊤ : Opens (ℝ × ℝ)))
  intro h
  -- over the plane, and then in the skein category, the ribbon is the identity
  have h1 : mk ((Diagram.fullTwist V true).toSurface.inclusion hle) = 𝟙 _ := by
    rw [← cancel_epi (eqToHom (hΦ _)), ← cancel_mono (eqToHom (hΦ _).symm), Category.assoc, ← hF,
      h, Φ.map_id, Category.comp_id, eqToHom_trans, eqToHom_refl]
  have h2 : SkeinCat.homMk ℤ θ ((Diagram.fullTwist V true).toSurface.inclusion hle) = 𝟙 _ := by
    rw [← cancel_epi (eqToHom (hΨ _)), ← cancel_mono (eqToHom (hΨ _).symm), Category.assoc, ← hG,
      h1, Ψ.map_id, Category.comp_id, eqToHom_trans, eqToHom_refl]
  -- there it is the coupon of the twist
  have h3 : SkeinCat.homMk ℤ θ ((Diagram.fullTwist V true).toSurface.inclusion hle) =
      (SkeinCat.pointCoupon ℤ θ hθ).map (θ.hom.app V) :=
    SkeinCat.homMk_toSurface_eq_of_eval_eq ℤ θ hθ (U := ⊤) (fun _ _ => trivial) hle
      (D := RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))
      (Diagram.fullTwist_figure V true) (SkeinCat.couponDiagram_figure (θ.hom.app V)) rfl
  have := SkeinCat.isEquivalence_pointCoupon_of_isRibbon ℤ hθ
  exact hV ((SkeinCat.pointCoupon ℤ θ hθ).map_injective
    (h3.symm.trans (h2.trans ((SkeinCat.pointCoupon ℤ θ hθ).map_id V).symm)))

end Skein

/-! ### Ribbon graphs over the open square -/

/-- Ribbon graphs over the square that a smooth deformation joins give one morphism. -/
theorem mk_eq_mk_of_isDeformableTo {A B : Boundary C} {F G : Diagram A B}
    (h : F.IsDeformableTo G) : mk F.toSurface = mk G.toSurface := by
  induction h with
  | rel F G h =>
    refine mk_eq_mk_of_isotopic (h.imp (fun h => ?_)
      FurtherNotions.SurfaceDeformation.isDeformationStep_toSurface_iff.2)
    exact Checks.SkeinCategory.isomorphic_of_figure_eq
      (G.figure_toSurface.trans ((congrArg _ h.symm).trans F.figure_toSurface.symm))
  | refl F => rfl
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih ih' => exact ih.trans ih'

/-- Ribbons slide along coupons: two coupons joined by a ribbon, and the same two coupons with the
ribbon attached elsewhere on their bases, give one morphism, although no motion of space carries the
one graph onto the other. -/
theorem mk_dumbbellSlide {C : Type} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
    (ε : Bool) (c : (dumbbellGraph ε).Colouring C) :
    mk (Diagram.dumbbell (A := Boundary.empty) (B := Boundary.empty) rfl rfl ε c).toSurface =
        mk (Diagram.dumbbellSlide rfl rfl ε c (1 / 6) (by norm_num)).toSurface ∧
      ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G)
        (Diagram.dumbbell (A := Boundary.empty) (B := Boundary.empty) rfl rfl ε c)
        (Diagram.dumbbellSlide rfl rfl ε c (1 / 6) (by norm_num)) :=
  ⟨mk_eq_mk_of_isDeformableTo (Diagram.isDeformableTo_dumbbellSlide rfl rfl ε c),
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide rfl rfl ε c⟩

/-- Coupons with different colours on a strand are different morphisms. -/
theorem mk_elementary_injective {V W : C} :
    Function.Injective fun f : V ⟶ W => mk (Diagram.elementary f).toSurface := by
  have e : ∀ f : V ⟶ W, Prod.snd '' (Diagram.elementary f).toSurface.figure.2 = {Arrow.mk f} :=
    fun f => (Set.range_comp _ _).symm.trans (Set.range_const (ι := Fin 1) (c := Arrow.mk f))
  intro f g h
  have h' := couponColours_eq_of_mk_eq h
  rw [e, e, Set.singleton_eq_singleton_iff] at h'
  exact Arrow.mk_injective _ _ h'

/-- A vertical ribbon is the identity of its end. -/
theorem mk_vertical (V : C) (d : Bool) :
    mk (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V d).toSurface =
      𝟙 _ :=
  mk_eq_id ((Diagram.isVertical_toSurface_iff _).2 (Diagram.vertical_isVertical _ _ _ _ V d))

end Published3.RibbonIsotopyCatSanity
