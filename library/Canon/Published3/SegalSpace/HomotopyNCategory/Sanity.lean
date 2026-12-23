import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.PostnikovTower.Sanity
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Published3.SegalSpace.HomotopyNCategory

/-!
# Tests for the homotopy n-categories of monoidal higher categories

* `isMonoidalHomotopyNCategory_id_iff`: the k-tuply monoidal n-categories are those that are their
  own homotopy n-categories; every monoid is one, with `k = 1`
  (`isMonoidalHomotopyNCategory_id_nerve_singleObj`), and the nerve of a non-trivial group, as a
  space, is none (`not_isMonoidalHomotopyNCategory_id_nerve_singleObj`).
* `IsTruncationMap.isMonoidalHomotopyNCategory`: for `k = 0` the truncations of an `(∞, n)`-category
  have the property; so the homotopy 0-category of a space is its set of path components
  (`isMonoidalHomotopyNCategory_of_bijective`).
* `injective_app`: what differs in an n-category stays different in its homotopy n-category, so that
  the maps from two points to one (`not_isMonoidalHomotopyNCategory_bool_to_unit`) and from a
  non-trivial monoid to the trivial one (`not_isMonoidalHomotopyNCategory_toUnit_nerve_singleObj`)
  are none.
* `IsMonoidalHomotopyNCategory.of_comp`: the homotopy n-category is unique.
-/

namespace Published3.SegalSpace.HomotopyNCategorySanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  NUpleSimplicialSpace

variable {n : ℕ} (k : ℕ)

/-- The k-tuply monoidal n-categories are their own homotopy n-categories. -/
theorem isMonoidalHomotopyNCategory_id_iff (X : NUpleSimplicialSpace.{u} n) :
    IsMonoidalHomotopyNCategory k (𝟙 X) ↔ IsKMonoidal k 0 X ∧ HasTruncatedCells 0 X :=
  ⟨fun h => h.1, fun h => ⟨h, fun Z _ _ =>
    (congrArg IsWeakEquivalence (coherentNat.precomp_id X Z)).mpr (isWeakEquivalence_id _)⟩⟩

variable {k}

/-- Two homotopy n-categories of `X` with a map under `X` between them are equivalent. -/
theorem IsMonoidalHomotopyNCategory.of_comp {X T T' : NUpleSimplicialSpace.{u} n} {f : X ⟶ T}
    {g : T ⟶ T'} (hf : IsMonoidalHomotopyNCategory k f)
    (hfg : IsMonoidalHomotopyNCategory k (f ≫ g)) : IsMonoidalHomotopyNCategory k g := by
  refine ⟨hfg.1, fun Z hZ hZ' => IsWeakEquivalence.of_comp_right (hf.2 Z hZ hZ') ?_⟩
  rw [← coherentNat.precomp_comp]
  exact hfg.2 Z hZ hZ'

/-- The product of a diagram with the walking object is the diagram. -/
theorem isIso_fst_cell (F : NUpleSimplicialSpace.{u} n) :
    IsIso (fst F (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) := by
  have key {G : NUpleSimplicialSpace.{u} n}
      (p q : G ⟶ 𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) : p = q := by
    ext l Δ x
    exact ULift.ext _ _ ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n l).elim _ _)
  refine ⟨lift (𝟙 F) ⟨fun l => ⟨fun _ => ↾fun _ => ULift.up (Quot.mk _ (toZero l.unop)),
    fun _ _ _ => rfl⟩, fun l l' f => ?_⟩, ?_, lift_fst _ _⟩
  · ext Δ x
    exact ULift.ext _ _ ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n l').elim _ _)
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (key _ _)

/-- For `k = 0` the truncation of an `(∞, n)`-category to an n-category has the property. -/
theorem IsTruncationMap.isMonoidalHomotopyNCategory {X T : NUpleSimplicialSpace.{u} n} {f : X ⟶ T}
    (hf : IsTruncationMap 0 f) : IsMonoidalHomotopyNCategory 0 f := by
  have h₀ (Z : NUpleSimplicialSpace.{u} n) : IsKMonoidal 0 0 Z ↔ IsInftyNCategory Z :=
    (isKMonoidal_zero_iff Z).trans (isHybrid_zero_iff Z)
  have hi (F Z : NUpleSimplicialSpace.{u} n) : IsWeakEquivalence (coherentNat.precomp
      (fst F (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) Z) := by
    have := isIso_fst_cell F
    have : IsIso (coherentNat.precomp
        (fst F (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) Z) :=
      ⟨coherentNat.precomp (inv (fst F _)) Z, by
        rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id], by
        rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
    exact isWeakEquivalence_of_isIso _
  refine ⟨⟨(h₀ T).2 hf.2.1.1, hf.2.1.2⟩, fun Z hZ hZ' => ?_⟩
  have h := hf.2.2 Z ⟨(h₀ Z).1 hZ, hZ'⟩ (op (zeroIndex n))
  refine IsWeakEquivalence.of_comp_right (hi X Z) ?_
  rw [← coherentNat.precomp_comp, ← whiskerRight_fst, coherentNat.precomp_comp]
  exact (hi T Z).comp h

/-- For a space, the map to its set of path components is its homotopy 0-category. -/
theorem isMonoidalHomotopyNCategory_of_bijective {K : SSet.{u}} [SSet.KanComplex K] {S : Type u}
    (p : K ⟶ discrete.obj S) (hp : Function.Bijective (discreteHomEquiv p)) :
    IsMonoidalHomotopyNCategory 0 ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map p) :=
  IsTruncationMap.isMonoidalHomotopyNCategory
    (PostnikovTowerSanity.isTruncationMap_zero_of_bijective p hp)

/-- Every monoid, as a monoidal 0-category, is its own homotopy 0-category. -/
theorem isMonoidalHomotopyNCategory_id_nerve_singleObj (M : Type u) [Monoid M] :
    IsMonoidalHomotopyNCategory 1
      (𝟙 (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))) :=
  (isMonoidalHomotopyNCategory_id_iff 1 _).2 ⟨isKMonoidal_nerve_singleObj M,
    PostnikovTowerSanity.hasTruncatedCells_discreteSpace (nerve (SingleObj M))⟩

/-- The nerve of a non-trivial group, as a space, is not its own homotopy 0-category: it is no
set. -/
theorem not_isMonoidalHomotopyNCategory_id_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsMonoidalHomotopyNCategory 0 (𝟙 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G)))) :=
  fun h => (PostnikovTowerSanity.kanComplex_and_not_isTruncatedSpace_nerve_singleObj G).2 h.1.2

/-- A k-tuply monoidal n-category with discrete levels embeds in its homotopy n-category. -/
theorem injective_app {V : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u}
    (hV : IsKMonoidal k 0 (V ⋙ discrete)) (hV' : HasTruncatedCells 0 (V ⋙ discrete))
    {T : NUpleSimplicialSpace.{u} n} {f : V ⋙ discrete ⟶ T} (hf : IsMonoidalHomotopyNCategory k f)
    (d : (Fin n → SimplexCategory)ᵒᵖ) : Function.Injective ((f.app d).app (op ⦋0⦌)) := by
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_isWeakEquivalence (hf.2 _ hV hV')).2
    (SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 (V ⋙ discrete))))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  have key (b : V.obj d) : b = π₀DiscreteEquiv (V.obj d) (SSet.π₀.mk
      ((coherentNat.evalAt (F := T) (G := V ⋙ discrete) d ((f.app d).app _ b)).app _ Z)) := by
    have e := congrArg (fun q => π₀DiscreteEquiv (V.obj d) (SSet.mapπ₀
      (coherentNat.evalAt (F := V ⋙ discrete) (G := V ⋙ discrete) d b) q)) hc
    refine Eq.trans ?_ (e.symm.trans ?_)
    · exact (congrArg (fun q => π₀DiscreteEquiv (V.obj d) (SSet.π₀.mk q))
        (coherentNat.evalAt_ofNatTrans (𝟙 (V ⋙ discrete)) d b)).symm
    · exact congrArg (fun t => π₀DiscreteEquiv (V.obj d) (SSet.π₀.mk (t.app (op ⦋0⦌) Z)))
        (coherentNat.precomp_evalAt (G := V ⋙ discrete) f d b)
  intro a b h
  rw [key a, key b, h]

/-- The map from two points to one point is no homotopy n-category: it identifies objects that are
not equivalent. -/
theorem not_isMonoidalHomotopyNCategory_bool_to_unit (n : ℕ) :
    ¬ IsMonoidalHomotopyNCategory 0
      (toUnit (NUpleSimplicialSpace.const n (discrete.obj Bool))) := by
  have hE := PostnikovTowerSanity.isTruncatedInftyNCategory_const_discrete 0 n Bool
  exact fun h => Bool.false_ne_true (injective_app (V := (Functor.const _).obj Bool)
    ((isKMonoidal_zero_iff _).2 ((isHybrid_zero_iff _).2 hE.1)) hE.2 h (op (zeroIndex n)) rfl)

/-- The map from a non-trivial monoid to the trivial one is no homotopy 0-category of monoidal
0-categories. -/
theorem not_isMonoidalHomotopyNCategory_toUnit_nerve_singleObj (M : Type u) [Monoid M]
    [Nontrivial M] : ¬ IsMonoidalHomotopyNCategory 1
      (toUnit (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete))) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  let p (m : M) : ComposableArrows (SingleObj M) 1 :=
    ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m
  have e : p a = p b := injective_app
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (SingleObj M))
    (isKMonoidal_nerve_singleObj M)
    (PostnikovTowerSanity.hasTruncatedCells_discreteSpace (nerve (SingleObj M))) h
    (op fun _ => ⦋1⦌) rfl
  have e' : Arrow.mk (T := SingleObj M) (X := SingleObj.star M) (Y := SingleObj.star M) a =
      Arrow.mk (X := SingleObj.star M) (Y := SingleObj.star M) b :=
    congrArg ComposableArrows.arrowEquiv e
  exact hab ((Arrow.mk_inj _ _).1 e')

end Published3.SegalSpace.HomotopyNCategorySanity
