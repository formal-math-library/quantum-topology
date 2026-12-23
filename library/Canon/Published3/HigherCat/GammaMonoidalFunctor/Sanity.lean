import Canon.Lemmas.Links3.HigherCat.GammaBraided
import Canon.Lemmas.Links3.HigherCat.LoopGammaTwist
import Canon.Published3.HigherCat.GammaMonoidalFunctor

/-!
# Tests for the monoidal functor of a map of special Γ-categories

Every map induces exactly one monoidal structure, and with it the functor is braided.  The identity
map induces the standard monoidal structure of the identity functor, and the monoidal structures
induced by two maps compose to the one induced by their composite.

A homomorphism of commutative monoids gives a map of the Γ-categories of their tuples, and this map
induces a monoidal structure.

The identity functor of a category may have many monoidal structures: on the one-object category of
the integers there is one for every integer `k`.  Only the one with `k = 0` is induced by the
identity map.
-/

namespace Published3

namespace GammaMonoidalFunctorSanity

universe v u

open CategoryTheory HigherCat GammaCategory SegalDiagram MonoidalCategory IntLoop
open scoped CategoryTheory.Prod

variable {P P' P'' : SegalGamma ⥤ Cat.{v, u}} {α : P ⟶ P'} {β : P' ⟶ P''}
  {hP : IsSpecial P} {hP' : IsSpecial P'} {hP'' : IsSpecial P''}

variable (α hP hP') in
/-- Every map of special Γ-categories induces a monoidal structure, and with it the functor is
braided for the symmetric monoidal structures of the two special Γ-categories. -/
theorem exists_isInducedMonoidal :
    letI := monoidalCategory hP
    letI := symmetricCategory hP
    letI := monoidalCategory hP'
    letI := symmetricCategory hP'
    ∃ b : (α.app (1 : ℕ)).toFunctor.Braided, IsInducedMonoidal α hP hP' b.toMonoidal :=
  (exists_braided_isInducedMonoidal α hP hP').imp fun _ h => h.1

/-- The identity of a special Γ-category induces the monoidal structure of the identity functor. -/
theorem isInducedMonoidal_id (hP : IsSpecial P) : IsInducedMonoidal (𝟙 P) hP hP
    (letI := monoidalCategory hP; (inferInstance : (𝟭 (gammaLevel P 1)).Monoidal)) := by
  intro W
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The monoidal structures induced by two maps compose to the one induced by their composite. -/
theorem isInducedMonoidal_comp
    {μ : @Functor.Monoidal _ _ (monoidalCategory hP) _ _ (monoidalCategory hP')
      (α.app (1 : ℕ)).toFunctor}
    {ν : @Functor.Monoidal _ _ (monoidalCategory hP') _ _ (monoidalCategory hP'')
      (β.app (1 : ℕ)).toFunctor}
    (hμ : IsInducedMonoidal α hP hP' μ) (hν : IsInducedMonoidal β hP' hP'' ν) :
    IsInducedMonoidal (α ≫ β) hP hP''
      (letI := monoidalCategory hP
       letI := monoidalCategory hP'
       letI := monoidalCategory hP''
       (inferInstance : ((α.app (1 : ℕ)).toFunctor ⋙ (β.app (1 : ℕ)).toFunctor).Monoidal)) := by
  let _ := monoidalCategory hP
  let _ := monoidalCategory hP'
  let _ := monoidalCategory hP''
  intro W
  let G := (β.app (1 : ℕ)).toFunctor
  let V := (α.app (2 : ℕ)).toFunctor.obj W
  have key : ∀ {X Y Z : gammaLevel P' 1} (h₀ : X = (segalFunctor P' 2).obj V 0)
      (h₁ : Y = (segalFunctor P' 2).obj V 1) (h : (gammaPr P' gammaFold).obj V = Z)
      (q₀ : G.obj X = _) (q₁ : G.obj Y = _) (q : _ = G.obj Z),
      Functor.LaxMonoidal.μ G X Y ≫
          G.map (fold hP' split₂ (eqToHom h₀) (eqToHom h₁) ≫ eqToHom h) =
        fold hP'' split₂ (W := (β.app (2 : ℕ)).toFunctor.obj V) (eqToHom q₀) (eqToHom q₁) ≫
          eqToHom q := by
    rintro X Y Z rfl rfl rfl q₀ q₁ q
    exact (congrArg (fun t => _ ≫ G.map t) (Category.comp_id _)).trans (hν V)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((G.map_comp _ _).symm.trans
    (congrArg (G.map ·) (hμ W))))).trans (key _ _ _ _ _ _)

/-- A monoidal structure on a functor is determined by its isomorphisms of tensor products. -/
theorem monoidal_ext {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
    [MonoidalCategory D] {F : C ⥤ D} (M N : F.Monoidal) (h : ∀ x y, M.μ x y = N.μ x y) :
    M = N := by
  have hε : M.ε = N.ε := by
    have h₁ := M.left_unitality (𝟙_ C)
    rw [N.left_unitality (𝟙_ C), h] at h₁
    have : IsIso (N.μ (𝟙_ C) (𝟙_ C)) := ⟨N.δ _ _, N.μ_δ _ _, N.δ_μ _ _⟩
    have : IsIso N.ε := ⟨N.η, N.ε_η, N.η_ε⟩
    rw [cancel_mono] at h₁
    have h₂ := congrArg (𝟙_ D ◁ N.ε ≫ ·) h₁
    simp only [whisker_exchange] at h₂
    exact ((whiskerRight_iff _ _).1 ((cancel_mono _).1 h₂)).symm
  refine Functor.Monoidal.ext hε (funext fun x => funext fun y => h x y) ?_
    (funext fun x => funext fun y => ?_)
  · have : IsIso N.ε := ⟨N.η, N.ε_η, N.η_ε⟩
    rw [← cancel_epi N.ε, N.ε_η, ← hε, M.ε_η]
  · have : IsIso (N.μ x y) := ⟨N.δ _ _, N.μ_δ _ _, N.δ_μ _ _⟩
    rw [← cancel_epi (N.μ x y), N.μ_δ, ← h, M.μ_δ]

/-- A map of special Γ-categories induces at most one monoidal structure. -/
theorem isInducedMonoidal_unique
    {μ ν : @Functor.Monoidal _ _ (monoidalCategory hP) _ _ (monoidalCategory hP')
      (α.app (1 : ℕ)).toFunctor}
    (hμ : IsInducedMonoidal α hP hP' μ) (hν : IsInducedMonoidal α hP hP' ν) : μ = ν := by
  let _ := monoidalCategory hP
  let _ := monoidalCategory hP'
  refine monoidal_ext μ ν fun x y => ?_
  let F := (α.app (1 : ℕ)).toFunctor
  let W := lift hP ![x, y]
  have : IsIso (F.map (fold hP split₂ (W := W) (𝟙 _) (𝟙 _))) :=
    (F.mapIso (foldIso hP split₂ (W := W) (Iso.refl _) (Iso.refl _))).isIso_hom
  have h : μ.μ _ _ = ν.μ _ _ := (cancel_mono (F.map (fold hP split₂ (W := W) (𝟙 _) (𝟙 _)))).1
    ((hμ W).trans (hν W).symm)
  let i := fstIso hP x y
  let j := sndIso hP x y
  have h₁ := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F μ.toLaxMonoidal _ _ _ _ i.hom j.hom
  have h₂ := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ F ν.toLaxMonoidal _ _ _ _ i.hom j.hom
  exact (cancel_mono (F.map (i.hom ⊗ₘ j.hom))).1 (h₁.symm.trans ((congrArg (_ ≫ ·) h).trans h₂))

section Elements

variable {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The map of Γ-categories of tuples given by a homomorphism of commutative monoids. -/
def discreteMap (f : M →+ N) : discreteGamma M ⟶ discreteGamma N :=
  Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom f)) typeToCat

/-- The tensor product of tuples of length one adds their entries. -/
theorem tensorObj_discreteGamma (x y : Discrete (Fin 1 → M)) :
    (tensorFunctor (segalDiagram_discreteGamma M)).obj (x, y) =
      Discrete.mk fun _ : Fin 1 => x.as 0 + y.as 0 := by
  have h : ∀ z : Discrete (Fin 1 → M), z = Discrete.mk fun _ => z.as 0 := fun z =>
    Discrete.ext (funext fun i => congrArg z.as (Subsingleton.elim _ _))
  exact (congrArg₂ (fun a b => (tensorFunctor (segalDiagram_discreteGamma M)).obj (a, b)) (h x)
    (h y)).trans (tensorFunctor_obj_discreteGamma _ _)

/-- The unit of the tuples is the tuple with entry zero. -/
theorem unitObj_discreteGamma :
    unitObj (segalDiagram_discreteGamma M) = Discrete.mk fun _ : Fin 1 => (0 : M) := by
  have h : ∀ (a : Fin 0 → M) (j : Fin 1), gammaPush gammaFromZero.hom.toFun a j = 0 := fun a j => by
    simp [gammaPush]
  exact Discrete.ext (funext fun j => h (lift (segalDiagram_discreteGamma M) Fin.elim0).as j)

/-- A homomorphism of commutative monoids gives a map of Γ-categories, which induces a monoidal
structure on the functor that sends an element to its image. -/
theorem exists_isInducedMonoidal_discreteMap (f : M →+ N) :
    ∃ μ, IsInducedMonoidal (discreteMap f) (segalDiagram_discreteGamma M)
      (segalDiagram_discreteGamma N) μ := by
  let _ := monoidalCategory (segalDiagram_discreteGamma M)
  let _ := monoidalCategory (segalDiagram_discreteGamma N)
  have h : ∀ {x y : gammaLevel (discreteGamma N) 1} (i j : x ⟶ y), i = j := fun {x y} i j =>
    Subsingleton.elim (α := Discrete.mk (Discrete.as x) ⟶ Discrete.mk (Discrete.as y)) i j
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso ?_
      μIso := fun x y => eqToIso ?_
      μIso_hom_natural_left := fun _ _ => h _ _
      μIso_hom_natural_right := fun _ _ => h _ _
      associativity := fun _ _ _ => h _ _
      left_unitality := fun _ => h _ _
      right_unitality := fun _ => h _ _ }, fun W => h _ _⟩
  · refine unitObj_discreteGamma.trans (Eq.symm ?_)
    refine (congrArg ((discreteMap f).app (1 : ℕ)).toFunctor.obj unitObj_discreteGamma).trans ?_
    exact Discrete.ext (funext fun _ => map_zero f)
  · refine (tensorObj_discreteGamma _ _).trans (Eq.symm ?_)
    refine (congrArg ((discreteMap f).app (1 : ℕ)).toFunctor.obj
      (tensorObj_discreteGamma x y)).trans ?_
    exact Discrete.ext (funext fun _ => map_add f _ _)

end Elements

/-- Only the monoidal structure with `k = 0` is induced by the identity map. -/
theorem isInducedMonoidal_twist_iff (k : ℤ) :
    IsInducedMonoidal (𝟙 (loopGamma ℤ)) (segalDiagram_loopGamma ℤ) (segalDiagram_loopGamma ℤ)
      (twist k) ↔ k = 0 := by
  have e : twist 0 = (inferInstance : (𝟭 IntLoop).Monoidal) := monoidal_ext _ _ fun x y => rfl
  constructor
  · intro h
    have h' := isInducedMonoidal_unique h (isInducedMonoidal_id (segalDiagram_loopGamma ℤ))
    exact congrArg (fun M : (𝟭 IntLoop).Monoidal => val (M.μ (𝟙_ _) (𝟙_ _))) h'
  · rintro rfl
    rw [e]
    exact isInducedMonoidal_id (segalDiagram_loopGamma ℤ)

end GammaMonoidalFunctorSanity

end Published3
