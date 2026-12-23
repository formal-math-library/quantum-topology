import Canon.Lemmas.HigherCat.UnderlyingSegalDiscrete
import Canon.Lemmas.Links3.SegalSpace.NerveInvertible
import Canon.Lemmas.Links3.SegalSpace.NerveSpace
import Canon.Published3.SegalSpace.Core

/-!
# Tests for invertible morphisms and maximal subspaces

* `existsUnique_groupoidLift`, `groupoidMap_comp_groupoidι`: the universal property of the groupoid
  above the `k`-morphisms, and its functoriality; `bijective_comp_groupoidι` is the case of a source
  whose morphisms are all invertible. In the discrete nerve of a category exactly the isomorphisms
  are left in it (`mem_range_groupoidι_iff`).
* `mem_range_underlyingι_iff`: the image of the underlying 2-fold Segal space for discrete levels.
* `toInverseData_edge`: an object goes to its identity arrow.
* `mem_inverseData_nerve_iff`: in the discrete nerve of a category the arrows with an inverse on
  each side are the chains `f`, `g`, `h` of arrows in which `f` and `h` are inverse to `g`.
* `isInvertible_of_mem_inverseData`: an arrow with an inverse on each side is invertible.
-/

namespace Published3.SegalSpace.CoreSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

section Groupoid

variable {n : ℕ} (k : ℕ) {X Y : NUpleSimplicialSpace.{u} n}

/-- A map that sends the `j`-morphisms to invertible ones for `j > k` factors in exactly one way. -/
theorem existsUnique_groupoidLift (f : Y ⟶ X) (hf : ∀ j : ℕ, k < j → j ≤ n →
    ∀ e : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      IsInvertible (X.cellLine j) ((f.app _).app (op ⦋0⦌) e)) :
    ∃! g : Y ⟶ groupoidAbove k X, g ≫ groupoidι k X = f :=
  ⟨groupoidLift k f hf, rfl, fun g hg => by
    ext m Δ s
    exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s) hg)⟩

/-- If all morphisms of `Y` are invertible, then every map from `Y` to `X` factors in exactly one
way through the underlying ∞-groupoid of `X`. -/
theorem bijective_comp_groupoidι (hY : ∀ j : ℕ, 0 < j → j ≤ n →
    ∀ e : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      IsInvertible (Y.cellLine j) e) :
    Function.Bijective fun g : Y ⟶ groupoidAbove 0 X => g ≫ groupoidι 0 X :=
  (Function.bijective_iff_existsUnique _).2 fun f =>
    existsUnique_groupoidLift 0 f fun j hj hjn e =>
      IsInvertible.map (X := Y.cellLine j) (X' := X.cellLine j)
        { app := fun a => f.app (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))
          naturality := fun _ _ _ => f.naturality _ } (hY j hj hjn e)

/-- The factorization is one of the map. -/
theorem groupoidLift_comp_groupoidι (f : Y ⟶ X) (hf : ∀ j : ℕ, k < j → j ≤ n →
    ∀ e : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      IsInvertible (X.cellLine j) ((f.app _).app (op ⦋0⦌) e)) :
    groupoidLift k f hf ≫ groupoidι k X = f :=
  rfl

/-- The induced map is the restriction of the map. -/
theorem groupoidMap_comp_groupoidι (f : Y ⟶ X) :
    groupoidMap k f ≫ groupoidι k X = groupoidι k Y ≫ f :=
  rfl

/-- The factorization of the inclusion itself is an isomorphism. -/
theorem isIso_groupoidLift (h : ∀ j : ℕ, k < j → j ≤ n →
      ∀ e : ((groupoidAbove k X).obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
        IsInvertible (X.cellLine j) (((groupoidAbove.inclusion k X).app _).app (op ⦋0⦌) e)) :
    IsIso (groupoidLift k (groupoidAbove.inclusion k X) h) :=
  inferInstanceAs (IsIso (𝟙 (groupoidAbove k X)))

/-- An isomorphism induces an isomorphism. -/
theorem isIso_groupoidMap (f : Y ⟶ X) [IsIso f] : IsIso (groupoidMap k f) :=
  ⟨groupoidMap k (inv f), by
    ext m Δ s
    exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s.1) (IsIso.hom_inv_id f)), by
    ext m Δ s
    exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s.1) (IsIso.inv_hom_id f))⟩

end Groupoid

/-- In the discrete nerve of a category exactly the isomorphisms are left in the underlying
∞-groupoid. -/
theorem mem_range_groupoidι_iff {C : Type u} [Category.{v} C] {x y : C} (f : x ⟶ y) :
    (show ((nerveSpace (0 : Fin 1) C).obj (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ from
      ComposableArrows.mk₁ f) ∈
      Set.range (((groupoidι 0 (nerveSpace (0 : Fin 1) C)).app _).app (op ⦋0⦌)) ↔ IsIso f := by
  refine Iff.trans ⟨?_, fun hf => ⟨⟨ComposableArrows.mk₁ f, fun v j hj hjn g => ?_⟩, rfl⟩⟩
    (isInvertible_nerve_iff f)
  · rintro ⟨s, hs⟩
    have h := (congrArg (IsInvertible _) (part_id _ _ s.1)).mp
      (s.2 (𝟙 _) 1 Nat.zero_lt_one le_rfl (𝟙 _))
    exact (congrArg (IsInvertible (nerve C ⋙ SimplicialObject.const _)) hs).mp h
  · obtain rfl : j = 1 := le_antisymm hjn hj
    exact isInvertible_restrict hf (g 0)

/-- The maps from the underlying n-fold Segal spaces commute with the induced maps. -/
theorem map_comp_underlyingι {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    (underlyingSegal n).map f ≫ underlyingι Y = underlyingι X ≫ f :=
  (underlyingSegalCounit n).naturality f

/-- In a 2-uple simplicial space with discrete levels the underlying 2-fold Segal space has the
simplices whose vertices in the first direction are degenerate in the second direction. -/
theorem mem_range_underlyingι_iff (V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)
    {k : Fin 2 → SimplexCategory} (v : V.obj (op k)) :
    v ∈ Set.range (((underlyingι (V ⋙ discrete)).app (op k)).app (op ⦋0⦌)) ↔
      HasDegenerateCorners V v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact hasDegenerateCorners_counit V (op k) x
  · intro hv
    refine ⟨((inv (toCorners V)).app (op k)).app (op ⦋0⦌) ⟨v, hv⟩, ?_⟩
    have h := (toCorners_incl V).symm
    rw [← IsIso.inv_comp_eq] at h
    exact congrArg (fun α => (α.app (op k)).app (op ⦋0⦌)
      (show (discrete.obj ((cornerSubfunctor V).obj (op k))) _⦋0⦌ from ⟨v, hv⟩)) h

variable (W : SimplicialObject SSet.{u})

/-- All edges of the inverse data of an object are its identity arrow. -/
theorem toInverseData_edge (θ : ⦋1⦌ ⟶ ⦋3⦌) :
    toInverseData W ≫ (inverseData W).ι ≫ W.map θ.op = W.σ 0 :=
  (W.map_comp _ _).symm.trans
    (congrArg (fun t => W.map (Quiver.Hom.op t)) (Subsingleton.elim _ _))

variable {W}

/-- An arrow with an inverse on each side is invertible. -/
theorem isInvertible_of_mem_inverseData {H : (W _⦋3⦌) _⦋0⦌}
    (hH : H ∈ (inverseData W).obj (op ⦋0⦌)) :
    IsInvertible W ((W.map (SimplexCategory.mkOfLe 1 2 (by decide)).op).app (op ⦋0⦌) H) := by
  have e (i : Fin 3) (j : Fin 4) (a b : Fin 4) (h : a ≤ b)
      (hθ : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.mkOfLe a b h) :
      (W.δ i).app (op ⦋0⦌) ((W.δ j).app (op ⦋0⦌) H) =
        (W.map (SimplexCategory.mkOfLe a b h).op).app (op ⦋0⦌) H := by
    rw [← hθ, op_comp, W.map_comp]
    rfl
  have h₁ := HoArrow.isComposite_of_triangle ((W.δ 0).app (op ⦋0⦌) H)
  have h₂ := HoArrow.isComposite_of_triangle ((W.δ 3).app (op ⦋0⦌) H)
  rw [e 2 0 1 2 (by decide) (by decide), e 1 0 1 3 (by decide) (by decide), hH.2] at h₁
  rw [e 0 3 1 2 (by decide) (by decide), e 1 3 0 2 (by decide) (by decide), hH.1] at h₂
  have key (i : Fin 2) (j : Fin 2) (h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ j)
      (g : (W _⦋1⦌) _⦋0⦌) :
      HoArrow.id ((W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) g) =
        HoArrow.ofEdge ((W.δ j ≫ W.σ 0).app (op ⦋0⦌) g) := by
    rw [HoArrow.id_eq_ofEdge, h]
    rfl
  have h₁' := (congrArg (HoArrow.IsComposite _ _) (key 0 1 (by decide) _)).mpr h₁
  have h₂' := (congrArg (HoArrow.IsComposite _ _) (key 1 0 (by decide) _)).mpr h₂
  exact (HoArrow.isIso_ofEdge_iff _).1 ⟨⟨_, h₁'⟩, _, h₂'⟩

/-- In the discrete nerve of a category the arrows with an inverse on each side are the arrows `g`
with arrows `f` and `h` that are inverse to `g` on the two sides. -/
theorem mem_inverseData_nerve_iff {C : Type u} [Category.{v} C] {x y : C} (f : y ⟶ x) (g : x ⟶ y)
    (h : y ⟶ x) :
    (show ((nerve C ⋙ SimplicialObject.const _) _⦋3⦌) _⦋0⦌ from ComposableArrows.mk₃ f g h) ∈
        (inverseData (nerve C ⋙ SimplicialObject.const _)).obj (op ⦋0⦌) ↔
      f ≫ g = 𝟙 y ∧ g ≫ h = 𝟙 x := by
  have key {a b : C} (p q : a ⟶ b) : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q ↔ p = q :=
    ComposableArrows.arrowEquiv.injective.eq_iff.symm.trans (Arrow.mk_inj _ _)
  rw [← key, ← key]
  refine and_congr (Eq.congr ?_ ?_) (Eq.congr ?_ ?_)
  all_goals
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- In a partial order every arrow with an inverse on each side is an identity. -/
theorem surjective_toInverseData {P : Type u} [PartialOrder P] :
    Function.Surjective ((toInverseData (nerve P ⋙ SimplicialObject.const _)).app (op ⦋0⦌)) := by
  rintro ⟨s, hs⟩
  obtain ⟨a, b, c, d, f, g, h, rfl⟩ := ComposableArrows.mk₃_surjective s
  refine ⟨ComposableArrows.mk₀ a, Subtype.ext ?_⟩
  obtain rfl : a = c := congrArg (fun t : ComposableArrows P 1 => t.obj 0) hs.1
  obtain rfl : b = d := (congrArg (fun t : ComposableArrows P 1 => t.obj 1) hs.2).symm
  obtain rfl : a = b := le_antisymm (leOfHom f) (leOfHom g)
  refine nerve.ext_of_isThin (funext fun i => ?_)
  fin_cases i <;> rfl

end Published3.SegalSpace.CoreSanity
