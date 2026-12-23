/-
Tests for the mapping path space of a map of simplicial sets.
-/
import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange
import Canon.Lemmas.Links3.SimplicialSet.MappingPathSpace
import Canon.Published3.SimplicialSet.InvertiblePathSpace.Sanity
import Canon.Published3.SimplicialSet.MappingPathSpace

/-!
# Tests for `Published3.MappingPathSpace`

* Maps into the mapping path space of `f : X ⟶ Y` are the pairs of a map to `X` and a cylinder in
  `Y` that starts at its image; the end point map takes the end of the cylinder.
* The map `f` is the composite of the constant paths, a section of the projection to `X`, and the
  end point map; the projection to `X` is a homotopy equivalence.
* For a Kan complex `Y` it is the mapping path object `Export.mappingPathSpace f` of invertible
  paths.
* Examples: from the initial vertex of `Δ[1]` a path leads to the other vertex, and no path leads
  from the terminal vertex to the initial one.
* The induced maps respect starts and ends, and they form a functor.
-/

namespace Published3.MappingPathSpaceSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
open Opposite MappingPathSpace

variable {W X Y X' Y' X'' Y'' : SSet.{u}}

/-- The map given by `x` and a cylinder `h` has the starts `x`, the cylinder `h` and the end of `h`
as ends. -/
theorem ofCylinder_spec {f : X ⟶ Y} (x : W ⟶ X) (h : W ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = x ≫ f) :
    ofCylinder x h h₀ ≫ start f = x ∧ commaCylinder (ofCylinder x h h₀) = h ∧
      ofCylinder x h h₀ ≫ finish f = ι₁ ≫ h :=
  ⟨ofCylinder_start _ _ _, commaCylinder_ofCylinder _ _ _, ofCylinder_finish _ _ _⟩

/-- Every map into the mapping path space is given by a unique pair of a map and a cylinder. -/
theorem bijective_ofCylinder (f : X ⟶ Y) :
    Function.Bijective fun p : {p : (W ⟶ X) × (W ⊗ Δ[1] ⟶ Y) // ι₀ ≫ p.2 = p.1 ≫ f} ↦
      ofCylinder p.1.1 p.1.2 p.2 := by
  constructor
  · rintro ⟨⟨x, h⟩, h₀⟩ ⟨⟨x', h'⟩, h₀'⟩ e
    have e₁ := congrArg (· ≫ start f) e
    have e₂ := congrArg commaCylinder e
    simp only [ofCylinder_start, commaCylinder_ofCylinder] at e₁ e₂
    exact Subtype.ext (Prod.ext e₁ e₂)
  · intro g
    refine ⟨⟨(g ≫ start f, commaCylinder g), ?_⟩, hom_ext (ofCylinder_start _ _ _)
      (commaCylinder_ofCylinder _ _ _)⟩
    exact (ι₀_cylinder g).trans (Category.assoc _ _ _).symm

/-- The constant paths are a section of the projection to `X`, and `f` is their composite with the
end point map. -/
theorem exists_section (f : X ⟶ Y) :
    ∃ c : X ⟶ comma f (𝟙 Y), c ≫ start f = 𝟙 X ∧ c ≫ finish f = f :=
  ⟨constPath f, constPath_start f, constPath_finish f⟩

/-- The projection to `X` is a homotopy equivalence: paths contract to their starts. -/
theorem isHomotopyEquivalence_start (f : X ⟶ Y) :
    InfinityFoundations.IsHomotopyEquivalence (start f) := by
  let P := comma f (𝟙 Y)
  let m : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ P ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ InfinityCat.intervalMin)
  have hm : ι₀ ≫ m = fst P Δ[1] ≫ ι₀ := by
    ext ⟨⟨d⟩⟩ z
    · rfl
    · exact congrArg Fin.val (min_eq_right (Fin.zero_le _))
  have hm₀ : ι₀ ▷ Δ[1] ≫ m = fst P Δ[1] ≫ ι₀ := by
    ext ⟨⟨d⟩⟩ z
    · rfl
    · exact congrArg Fin.val (min_eq_left (Fin.zero_le _))
  have hm₁ : ι₁ ▷ Δ[1] ≫ m = 𝟙 _ := by
    ext ⟨⟨d⟩⟩ z
    · rfl
    · exact congrArg Fin.val (min_eq_right (Fin.le_last _))
  have h₀ : ι₀ ≫ m ≫ commaCylinder (𝟙 P) = (fst P Δ[1] ≫ start f) ≫ f := by
    rw [reassoc_of% hm, ι₀_cylinder, Category.id_comp, Category.assoc]
  let k : P ⊗ Δ[1] ⟶ P := ofCylinder (fst P Δ[1] ≫ start f) (m ≫ commaCylinder (𝟙 P)) h₀
  have hk : commaCylinder k = m ≫ commaCylinder (𝟙 P) := commaCylinder_ofCylinder _ _ h₀
  have hk' : k ≫ start f = fst P Δ[1] ≫ start f := ofCylinder_start _ _ h₀
  refine ⟨constPath f, ⟨InfinityCat.homotopyOfCylinder k (hom_ext ?_ ?_) (hom_ext ?_ ?_)⟩,
    ⟨constPath_start f ▸ .refl _⟩⟩
  · rw [Category.assoc, hk', ι₀_fst_assoc, Category.assoc, constPath_start, Category.comp_id]
  · rw [commaCylinder_comp, hk, reassoc_of% hm₀, ι₀_cylinder, Category.id_comp, commaCylinder_comp,
      commaCylinder_constPath, whiskerRight_fst_assoc]
  · rw [Category.assoc, hk', ι₁_fst_assoc, Category.id_comp]
  · rw [commaCylinder_comp, hk, reassoc_of% hm₁]

/-- For a Kan complex `Y` all paths are invertible: the mapping path space of `f : X ⟶ Y` is then
the mapping path object of invertible paths, with the same starts and ends. -/
theorem exists_iso_mappingPathSpace [KanComplex Y] (f : X ⟶ Y) :
    ∃ e : Export.mappingPathSpace f ≅ comma f (𝟙 Y),
      e.hom ≫ start f = Export.mappingPathSpace.start f ∧
        e.hom ≫ finish f = InvertiblePathSpace.finish f := by
  let P := Export.mappingPathSpace f
  let C := comma f (𝟙 Y)
  have eval {W : SSet.{u}} (p : W ⟶ (ihom Δ[1]).obj Y) (i : Fin 2) : p ≫ evalArrow Y i =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ uncurry p := by
    rw [evalArrow, ← Category.assoc, comp_lift, comp_const, Category.comp_id, uncurry_eq,
      ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  let p : P ⟶ (ihom Δ[1]).obj Y := InvertiblePathSpace.path f
  let c : P ⊗ Δ[1] ⟶ Y := lift (snd P Δ[1]) (fst P Δ[1]) ≫ uncurry p
  have hc : ι₀ ≫ c = Export.mappingPathSpace.start f ≫ f :=
    (eval p 0).symm.trans (InvertiblePathSpaceSanity.path_evalArrow_zero f)
  let i : P ⟶ C := ofCylinder (Export.mappingPathSpace.start f) c hc
  have hi : i ≫ start f = Export.mappingPathSpace.start f := ofCylinder_start _ _ hc
  have hic : commaCylinder i = c := commaCylinder_ofCylinder _ _ hc
  let q : C ⟶ (ihom Δ[1]).obj Y := curry (lift (snd Δ[1] C) (fst Δ[1] C) ≫ commaCylinder (𝟙 C))
  have hq : Subcomplex.range q ≤ Export.invertiblePaths Y := fun _ _ _ _ ↦
    nonempty_invStruct_of_kanComplex (Edge.mk' _)
  have hq₀ : q ≫ evalArrow Y 0 = start f ≫ f := by
    rw [eval, uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact (ι₀_cylinder (𝟙 C)).trans (Category.id_comp _)
  let j : C ⟶ P := pullback.lift (start f) (Subcomplex.lift q hq) (by
    rw [Subcomplex.lift_ι_assoc, hq₀])
  have hj : j ≫ Export.mappingPathSpace.start f = start f := pullback.lift_fst _ _ _
  have hjp : j ≫ p = q := (pullback.lift_snd_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)
  have hiq : i ≫ q = p := uncurry_injective (by
    have h : Δ[1] ◁ i ≫ lift (snd Δ[1] C) (fst Δ[1] C) =
      lift (snd Δ[1] P) (fst Δ[1] P) ≫ i ▷ Δ[1] := by ext : 1 <;> simp
    rw [uncurry_natural_left, uncurry_curry, reassoc_of% h, ← commaCylinder_eq i, hic,
      ← Category.assoc, lift_snd_fst_comp_lift_snd_fst_eq_id, Category.id_comp])
  refine ⟨⟨i, j, InvertiblePathSpaceSanity.hom_ext ?_ ?_, hom_ext ?_ ?_⟩, hi,
    (ofCylinder_finish _ _ hc).trans (eval p 1).symm⟩
  · rw [Category.assoc, hj, hi, Category.id_comp]
  · exact (Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) hjp).trans (hiq.trans (Category.id_comp _).symm))
  · rw [Category.assoc, hi, hj, Category.id_comp]
  · have h : j ▷ Δ[1] ≫ lift (snd P Δ[1]) (fst P Δ[1]) =
      lift (snd C Δ[1]) (fst C Δ[1]) ≫ Δ[1] ◁ j := by ext : 1 <;> simp
    rw [commaCylinder_comp, hic, reassoc_of% h, ← uncurry_natural_left, hjp, uncurry_curry,
      ← Category.assoc, lift_snd_fst_comp_lift_snd_fst_eq_id, Category.id_comp]

/-- The end point map reaches the vertices to which an edge leads from the image of `f`. -/
theorem mem_range_finish_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    y ∈ Set.range ((finish f).app (op ⦋0⦌)) ↔
      ∃ (x : X _⦋0⦌) (e : Y _⦋1⦌), Y.δ 1 e = f.app _ x ∧ Y.δ 0 e = y := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨g, rfl⟩ := yonedaEquiv.surjective v
    let j : Δ[1] ⟶ Δ[0] ⊗ Δ[1] := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
    have h₀ : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ j = ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
    have h₁ : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ j = ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
    refine ⟨yonedaEquiv (g ≫ start f), yonedaEquiv (j ≫ commaCylinder g),
      (δ_yonedaEquiv _).1.trans ?_, (δ_yonedaEquiv _).2.trans ?_⟩
    · rw [← Category.assoc, h₀, ι₀_cylinder, ← Category.assoc, yonedaEquiv_comp]
    · rw [← Category.assoc, h₁, ι₁_cylinder, yonedaEquiv_comp]
  · rintro ⟨x, e, hx, rfl⟩
    obtain ⟨v, -, hv⟩ := exists_vertex f x e hx
    exact ⟨v, hv⟩

/-- From the initial vertex of `Δ[1]` a path leads to the other vertex. -/
theorem exists_finish_eq_one :
    ∃ v, (finish (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u}))).app (op ⦋0⦌) v =
      stdSimplex.obj₀Equiv.symm 1 := by
  refine (mem_range_finish_iff _ _).2 ⟨stdSimplex.obj₀Equiv.symm 0,
    stdSimplex.edge 1 0 1 (Fin.zero_le _), ?_, ?_⟩ <;>
  exact SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ by fin_cases j; rfl

/-- From the terminal vertex of `Δ[1]` no path leads to the initial one. -/
theorem not_exists_finish_eq_zero :
    ¬ ∃ v, (finish (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ (Δ[1] : SSet.{u}))).app
      (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0 := by
  intro h
  obtain ⟨x, e, h₁, h₀⟩ := (mem_range_finish_iff _ _).1 h
  have := (stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)
  have h₁' := congrArg (fun z ↦ stdSimplex.asOrderHom z 0) h₁
  have h₀' := congrArg (fun z ↦ stdSimplex.asOrderHom z 0) h₀
  exact absurd (h₁'.symm.le.trans (this.trans h₀'.le)) (show ¬ ((1 : Fin 2) ≤ 0) by decide)

/-- The induced map respects starts and ends and sends a path to its image. -/
theorem map_spec {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    map a b h ≫ start f' = start f ≫ a ∧ map a b h ≫ finish f' = finish f ≫ b ∧
      ∀ g : W ⟶ comma f (𝟙 Y), commaCylinder (g ≫ map a b h) = commaCylinder g ≫ b :=
  ⟨map_start a b h, map_finish a b h, commaCylinder_comp_map a b h⟩

/-- The induced maps form a functor. -/
theorem map_functor {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (h' : f' ≫ b' = a' ≫ f'')
    (h'' : f ≫ b ≫ b' = (a ≫ a') ≫ f'') (hi : f ≫ 𝟙 Y = 𝟙 X ≫ f) :
    map (𝟙 X) (𝟙 Y) hi = 𝟙 _ ∧ map a b h ≫ map a' b' h' = map (a ≫ a') (b ≫ b') h'' :=
  ⟨map_id _, map_comp a b h a' b' h' h''⟩

end Published3.MappingPathSpaceSanity
