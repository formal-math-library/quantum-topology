import Canon.CobordismLurie.AnyUniverse.Proofs.Lift.Equivariant
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Equivariant maps into constructions on large targets

Let a simplicial group act on the values of a construction of spaces from `Γ`-objects.  The
equivariant maps from a small simplicial set to those values form a construction with small support
when the given one has it, with Kan values when the group acts freely on the source.  For lifted
groups, sources and values the equivariant maps are the lifted small ones, compatibly with
composition and with the maps given by pairings.

## Main definitions

* `StandardForms.AnySize.equivariantInto S F`: equivariant maps from `S` to the values of `F`.
* `StandardForms.AnySize.equivariantLift S J hJ`: equivariant maps between lifts are lifted ones.

## Main results

* `StandardForms.AnySize.HasSmallSupport.equivariantInto`: equivariant maps have small support.
* `StandardForms.AnySize.equivariantLift_curry`, `StandardForms.AnySize.equivariantLift_postcomp`:
  the lift is compatible with pairings and with composition.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse
open CobordismLow (equivariantPostcomp)

noncomputable section

namespace StandardForms.AnySize

section Construction

variable {n : ℕ} {G : SSet.{w}} [GrpObj G]

/-- The equivariant maps from a simplicial set `S` to the values of a construction with an action
of a simplicial group. -/
def equivariantInto (S : SSet.{w}) [ModObj G S]
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ Mod SSet.{w} G) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := (equivariantHom G S (F.obj C).X).toSSet
  map i := equivariantPostcomp S (F.map i).hom
  map_id C := by
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
      (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (fun φ => φ.hom.app c (a.1.app c b p)) (F.map_id C)
  map_comp i j := by
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
      (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (fun φ => φ.hom.app c (a.1.app c b p)) (F.map_comp i j)

variable {S : SSet.{w}} [ModObj G S]
  {F F' : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ Mod SSet.{w} G}

/-- Composition of the equivariant maps out of `S` with an equivariant natural map. -/
def equivariantIntoMap (t : F ⟶ F') : equivariantInto S F ⟶ equivariantInto S F' where
  app C := equivariantPostcomp S (t.app C).hom
  naturality C D i := by
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
      (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (fun φ => φ.hom.app c (a.1.app c b p)) (t.naturality i)

/-- Equivariant maps out of a free simplicial set into Kan values form a Kan complex. -/
theorem KeepsKan.equivariantInto (hF : KeepsKan (F ⋙ Mod.forget _))
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : S.obj c),
      Function.Injective fun g : G.obj c => smulApp G S g p) :
    KeepsKan (equivariantInto S F) := fun C hC =>
  have : SSet.KanComplex (F.obj C).X := hF C hC
  Equivariant.kanComplex_equivariantHom (Y := (F.obj C).X) hfree

/-- Equivariant maps from a small simplicial set into a construction with small support have small
support. -/
theorem HasSmallSupport.equivariantInto (hF : HasSmallSupport (F ⋙ Mod.forget _))
    (hS : ∀ m, Small.{0} (S.obj m)) : HasSmallSupport (equivariantInto S F) := by
  have hinj : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (Y : SubDiagram (Functor.uncurry.obj C)) (m : SimplexCategoryᵒᵖ),
      Function.Injective ((F.map Y.curriedIncl).hom.app m) := fun C Y m =>
    have := hF.mono C Y
    (CategoryTheory.mono_iff_injective _).1
      (inferInstance : Mono (((F ⋙ Mod.forget _).map Y.curriedIncl).app m))
  refine ⟨fun C Y => mono_of_injective _ fun m => equivariantPostcomp_injective _ (hinj C Y) m,
    fun C K hK s => ?_⟩
  let u : K ⊗ S ⟶ (F.obj C).X :=
    { app := fun c => ↾fun x => (s.app c x.1).1.app c (𝟙 c) x.2
      naturality := fun c d θ => ConcreteCategory.hom_ext _ _ fun x => by
        show (s.app d (K.map θ x.1)).1.app d (𝟙 d) (S.map θ x.2) =
          (F.obj C).X.map θ ((s.app c x.1).1.app c (𝟙 c) x.2)
        rw [NatTrans.naturality_apply s θ x.1]
        refine Eq.trans ?_ (ConcreteCategory.congr_hom ((s.app c x.1).1.naturality θ (𝟙 c)) x.2)
        show (s.app c x.1).1.app d (θ ≫ 𝟙 d) _ = (s.app c x.1).1.app d (𝟙 c ≫ θ) _
        rw [Category.comp_id, Category.id_comp]
        rfl }
  obtain ⟨T, hT, h⟩ := hF.exists_support C (K ⊗ S)
    (fun c => have := hK c; have := hS c; inferInstanceAs (Small.{0} (K.obj c × S.obj c))) u
  refine ⟨T, hT, fun Y hY => ?_⟩
  obtain ⟨t, ht⟩ := h Y hY
  exact exists_lift_equivariantHom _ (hinj C Y) s t
    fun c x p => congrArg (fun g : K ⊗ S ⟶ _ => g.app c (x, p)) ht

end Construction

section Lift

variable {G S K L : SSet.{0}} [GrpObj G] [ModObj G S] [ModObj G K] [ModObj G L]
  {K' L' : SSet.{w}} [ModObj (liftSSet.{w} G) K'] [ModObj (liftSSet.{w} G) L']

/-- An isomorphism out of the lift of a small space with an action carries the lifted action to
the given one. -/
abbrev CarriesAction (G : SSet.{0}) [GrpObj G] [ModObj G K] [ModObj (liftSSet.{w} G) K']
    (J : SSet.uliftFunctor.{w, 0}.obj K ≅ K') : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (g : (liftSSet.{w} G).obj c) (k : K.obj c),
    smulApp (liftSSet.{w} G) K' g (J.hom.app c ⟨k⟩) = J.hom.app c ⟨smulApp G K (ULift.down g) k⟩

variable (S) in
/-- The equivariant maps between lifted small spaces with actions are the lifted ones. -/
def equivariantLift (J : SSet.uliftFunctor.{w, 0}.obj K ≅ K') (hJ : CarriesAction G J) :
    SSet.uliftFunctor.{w, 0}.obj (equivariantHom G S K).toSSet ≅
      (equivariantHom (liftSSet.{w} G) (liftSSet.{w} S) K').toSSet :=
  @asIso _ _ _ _
    (@liftEquivariantHom G S K _ _ _ (liftSSet.grpObj G).toMonObj (liftSSet.modObj G S) K'
      (inferInstance : ModObj (liftSSet.{w} G) K') (fun _ _ _ => rfl) J.hom hJ)
    (@isIso_liftEquivariantHom G S K _ _ _ (liftSSet.grpObj G).toMonObj (liftSSet.modObj G S) K'
      (inferInstance : ModObj (liftSSet.{w} G) K') (fun _ _ _ => rfl) J.hom _ hJ)

/-- The map to equivariant maps given by a pairing which is the lift of a small one is the lifted
map. -/
theorem equivariantLift_curry {W : SSet.{0}} {W' : SSet.{w}} {p : W ⊗ S ⟶ K}
    (hp : ∀ (c : SimplexCategoryᵒᵖ) (x : W.obj c) (g : G.obj c) (s : S.obj c),
      p.app c (x, smulApp G S g s) = smulApp G K g (p.app c (x, s)))
    {p' : W' ⊗ liftSSet.{w} S ⟶ K'}
    (hp' : ∀ (c : SimplexCategoryᵒᵖ) (x : W'.obj c) (g : (liftSSet.{w} G).obj c)
      (s : (liftSSet.{w} S).obj c),
      p'.app c (x, smulApp _ _ g s) = smulApp _ K' g (p'.app c (x, s)))
    (I : SSet.uliftFunctor.{w, 0}.obj W ≅ W') (J : SSet.uliftFunctor.{w, 0}.obj K ≅ K')
    (hJ : CarriesAction G J)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (x : W.obj c) (s : S.obj c),
      p'.app c (I.hom.app c ⟨x⟩, (ULift.up s : ULift.{w} _)) = J.hom.app c ⟨p.app c (x, s)⟩) :
    I.hom ≫ equivariantHom.curry (liftSSet.{w} G) p' hp' =
      SSet.uliftFunctor.{w, 0}.map (equivariantHom.curry G p hp) ≫
        (equivariantLift S J hJ).hom := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
    (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  show p'.app c (W'.map b (I.hom.app n a), s) = J.hom.app c ⟨p.app c (W.map b a.down, s.down)⟩
  rw [← NatTrans.naturality_apply]
  exact h c _ _

/-- Composition of equivariant maps with the lift of a small equivariant map is the lifted
composition. -/
theorem equivariantLift_postcomp {q : K ⟶ L} [IsModHom G q] {q' : K' ⟶ L'}
    [IsModHom (liftSSet.{w} G) q'] {J : SSet.uliftFunctor.{w, 0}.obj K ≅ K'}
    (hJ : CarriesAction G J) {I : SSet.uliftFunctor.{w, 0}.obj L ≅ L'} (hI : CarriesAction G I)
    (h : J.hom ≫ q' = SSet.uliftFunctor.{w, 0}.map q ≫ I.hom) :
    (equivariantLift S J hJ).hom ≫ equivariantPostcomp (liftSSet.{w} S) q' =
      SSet.uliftFunctor.{w, 0}.map (equivariantPostcomp S q) ≫ (equivariantLift S I hI).hom := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
    (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg (fun φ => φ.app c (ULift.up (a.down.1.app c b s.down))) h

end Lift

end StandardForms.AnySize

end
