/-
Tests for completely balanced functors of three variables.
-/
import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Canon.Lemmas.Links3.TensorCat.TwistedBimodule
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.Published3.TensorCat.CompletelyBalanced
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

namespace Published3.CompletelyBalancedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TwistedBimodule

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

section general

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [BimoduleCategory C D N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction D P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- With the third variable fixed, a completely balanced functor is a `C`-balanced functor of the
first two variables. -/
theorem exists_balancedFunctor_fst (F : CompletelyBalancedFunctor k C D M N P L) (p : P) :
    ∃ (B : BalancedFunctor k C M N L)
      (e : B.functor ≅ F.functor ⋙
        (Functor.whiskeringRight N (P ⥤ L) L).obj ((evaluation P L).obj p)),
      ∀ (m : M) (c : C) (n : N),
        (B.balancing m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
          (e.hom.app (m ⊙ᵣ c)).app n ≫ (F.balancingFst m c n p).hom :=
  ⟨{ functor := F.functor ⋙
        (Functor.whiskeringRight N (P ⥤ L) L).obj ((evaluation P L).obj p)
     isRightExactBilinear :=
       ⟨fun m => (F.isRightExactBilinear m).2 p, fun n => F.isRightExactLinear n p⟩
     balancing := fun m c n => F.balancingFst m c n p
     balancing_naturality := fun f x g => by
       simpa using F.balancingFst_naturality f x g (𝟙 p)
     pentagon := fun m c c' n => F.pentagonFst m c c' n p
     triangle := fun m n => F.triangleFst m n p }, Iso.refl _, fun m c n => by simp⟩

/-- With the first variable fixed, a completely balanced functor is a `D`-balanced functor of the
last two variables. -/
theorem exists_balancedFunctor_snd (F : CompletelyBalancedFunctor k C D M N P L) (m : M) :
    ∃ (B : BalancedFunctor k D N P L) (e : B.functor ≅ F.functor.obj m),
      ∀ (n : N) (d : D) (p : P),
        (B.balancing n d p).hom ≫ (e.hom.app n).app (d ⊙ₗ p) =
          (e.hom.app (n ⊙ᵣ d)).app p ≫ (F.balancingSnd m n d p).hom :=
  ⟨{ functor := F.functor.obj m
     isRightExactBilinear := F.isRightExactBilinear m
     balancing := fun n d p => F.balancingSnd m n d p
     balancing_naturality := fun g y h => by
       simpa using F.balancingSnd_naturality (𝟙 m) g y h
     pentagon := fun n d d' p => F.pentagonSnd m n d d' p
     triangle := fun n p => F.triangleSnd m n p }, Iso.refl _, fun m c n => by simp⟩

end general

section composition

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [BimoduleCategory C D N]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalRightAction D Q]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction D P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balancing of a balanced functor is natural in its first variable. -/
theorem balancing_naturality_left (B : BalancedFunctor k D Q P L) {q q' : Q} (f : q ⟶ q') (d : D)
    (p : P) : (B.functor.map (f ⊵ᵣ d)).app p ≫ (B.balancing q' d p).hom =
      (B.balancing q d p).hom ≫ (B.functor.map f).app (d ⊙ₗ p) := by
  simpa using B.balancing_naturality f (𝟙 d) (𝟙 p)

/-- Let `B₁ : M × N → Q` be `C`-balanced and `B₂ : Q × P → L` be `D`-balanced, and let `B₁` commute
with the right actions of `D` on `N` and on `Q`, by isomorphisms `B₁ (m, n ⊙ᵣ d) ≅ B₁ (m, n) ⊙ᵣ d`
that are natural and compatible with the balancing of `B₁`.  This is the situation of an iterated
relative tensor product, with `Q = M ⊠_C N`.  Then `(m, n, p) ↦ B₂ (B₁ (m, n), p)` is completely
balanced: the first balancing is that of `B₁`, and the second is made of the isomorphism above and
of the balancing of `B₂`. -/
theorem exists_comp (B₁ : BalancedFunctor k C M N Q)
    [∀ m, Functor.RightLinear (B₁.functor.obj m) D]
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (d : D),
      (B₁.functor.map f).app (n ⊙ᵣ d) ≫ δᵣ (B₁.functor.obj m') n d =
        δᵣ (B₁.functor.obj m) n d ≫ (B₁.functor.map f).app n ⊵ᵣ d)
    (h₂ : ∀ (m : M) (c : C) (n : N) (d : D),
      (B₁.balancing m c (n ⊙ᵣ d)).hom ≫
          (B₁.functor.obj m).map (BimoduleCategory.middleAssocIso c n d).inv ≫
            δᵣ (B₁.functor.obj m) (c ⊙ₗ n) d =
        δᵣ (B₁.functor.obj (m ⊙ᵣ c)) n d ≫ (B₁.balancing m c n).hom ⊵ᵣ d)
    (B₂ : BalancedFunctor k D Q P L) :
    ∃ (F : CompletelyBalancedFunctor k C D M N P L)
      (e : F.functor ≅ B₁.functor ⋙ (Functor.whiskeringRight N Q (P ⥤ L)).obj B₂.functor),
      (∀ (m : M) (c : C) (n : N) (p : P),
        (F.balancingFst m c n p).hom ≫ ((e.hom.app m).app (c ⊙ₗ n)).app p =
          ((e.hom.app (m ⊙ᵣ c)).app n).app p ≫ (B₂.functor.map (B₁.balancing m c n).hom).app p) ∧
      ∀ (m : M) (n : N) (d : D) (p : P),
        (F.balancingSnd m n d p).hom ≫ ((e.hom.app m).app n).app (d ⊙ₗ p) =
          ((e.hom.app m).app (n ⊙ᵣ d)).app p ≫
            (B₂.functor.map (δᵣ (B₁.functor.obj m) n d)).app p ≫
              (B₂.balancing ((B₁.functor.obj m).obj n) d p).hom :=
  ⟨{ functor := B₁.functor ⋙ (Functor.whiskeringRight N Q (P ⥤ L)).obj B₂.functor
     isRightExactLinear := fun n p =>
       (B₁.isRightExactBilinear.2 n).comp (B₂.isRightExactBilinear.2 p)
     isRightExactBilinear := fun m =>
       ⟨fun n => B₂.isRightExactBilinear.1 _,
         fun p => (B₁.isRightExactBilinear.1 m).comp (B₂.isRightExactBilinear.2 p)⟩
     balancingFst := fun m c n p => (B₂.functor.mapIso (B₁.balancing m c n)).app p
     balancingSnd := fun m n d p =>
       (B₂.functor.mapIso (Functor.RightLinear.μᵣIso (B₁.functor.obj m) n d).symm).app p ≪≫
         B₂.balancing ((B₁.functor.obj m).obj n) d p
     balancingFst_naturality := fun {m m' c c' n n' p p'} f x g h => by
       have := congrArg (fun t => (B₂.functor.map t).app p) (B₁.balancing_naturality f x g)
       simp only [Functor.map_comp, NatTrans.comp_app] at this
       simp [reassoc_of% this]
     balancingSnd_naturality := fun {m m' n n' d d' p p'} f g y h => by
       have e₁ : (B₁.functor.map f).app (n ⊙ᵣ d) ≫ (B₁.functor.obj m').map (g ⊙ᵣₘ y) ≫
           δᵣ (B₁.functor.obj m') n' d' =
             δᵣ (B₁.functor.obj m) n d ≫
               (((B₁.functor.map f).app n ≫ (B₁.functor.obj m').map g) ⊙ᵣₘ y) := by
         rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def,
           Functor.map_comp, Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc,
           reassoc_of% h₁ f n d]
         simp
       have e₂ := B₂.balancing_naturality
         ((B₁.functor.map f).app n ≫ (B₁.functor.obj m').map g) y h
       have e₃ := congrArg (fun t => (B₂.functor.map t).app p) e₁
       simp only [Functor.map_comp, NatTrans.comp_app] at e₂ e₃
       simp [reassoc_of% e₃, e₂]
     pentagonFst := fun m c c' n p => by
       have := congrArg (fun t => (B₂.functor.map t).app p) (B₁.pentagon m c c' n)
       simpa using this
     pentagonSnd := fun m n d d' p => by
       have e₁ := congrArg (fun t => (B₂.functor.map t).app p)
         (δᵣ_associativity (B₁.functor.obj m) n d d')
       simp only [Functor.map_comp, NatTrans.comp_app] at e₁
       have e₂ := B₂.pentagon ((B₁.functor.obj m).obj n) d d' p
       have e₃ := balancing_naturality_left B₂ (δᵣ (B₁.functor.obj m) n d) d' p
       simp [← reassoc_of% e₃, ← e₂, reassoc_of% e₁]
     triangleFst := fun m n p => by
       have := congrArg (fun t => (B₂.functor.map t).app p) (B₁.triangle m n)
       simpa using this
     triangleSnd := fun m n p => by
       have e₁ := congrArg (fun t => (B₂.functor.map t).app p)
         (δᵣ_unitality_hom (C := D) (B₁.functor.obj m) n)
       simp only [Functor.map_comp, NatTrans.comp_app] at e₁
       simp [B₂.triangle, -μᵣ_unitality, e₁]
     consistency := fun m c n d p => by
       have e₁ := congrArg (fun t => (B₂.functor.map t).app p) (h₂ m c n d)
       simp only [Functor.map_comp, NatTrans.comp_app] at e₁
       have e₂ := balancing_naturality_left B₂ (B₁.balancing m c n).hom d p
       simp [reassoc_of% e₁, e₂] },
    Iso.refl _, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩

end composition

section tensorTriple

variable {k : Type w} [Field k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalCategory V]

/-- The tensor product `(X ⊗ Y) ⊗ Z` of three objects of a linear monoidal category is completely
balanced over the category itself, with both balancings made of associators. -/
theorem exists_tensorTriple (h : IsRightExactBilinear k (curriedTensor V)) :
    ∃ (F : CompletelyBalancedFunctor k V V V V V V) (e : F.functor ≅ tensorTriple V),
      (∀ X A Y Z : V, (F.balancingFst X A Y Z).hom ≫ ((e.hom.app X).app (A ⊗ Y)).app Z =
        ((e.hom.app (X ⊗ A)).app Y).app Z ≫ (α_ X A Y).hom ▷ Z) ∧
      ∀ X Y A Z : V, (F.balancingSnd X Y A Z).hom ≫ ((e.hom.app X).app Y).app (A ⊗ Z) =
        ((e.hom.app X).app (Y ⊗ A)).app Z ≫ (α_ X Y A).inv ▷ Z ≫ (α_ (X ⊗ Y) A Z).hom :=
  ⟨{ functor := tensorTriple V
     isRightExactLinear := isRightExactLinear_tensorTriple h
     isRightExactBilinear := isRightExactBilinear_tensorTriple_obj h
     balancingFst := fun X A Y Z => whiskerRightIso (α_ X A Y) Z
     balancingSnd := fun X Y A Z => whiskerRightIso (α_ X Y A).symm Z ≪≫ α_ (X ⊗ Y) A Z
     balancingFst_naturality := fun {X X' A A' Y Y' Z Z'} f x g h => by
       change ((f ⊗ₘ x) ▷ Y) ▷ Z ≫ ((X' ⊗ A') ◁ g) ▷ Z ≫ ((X' ⊗ A') ⊗ Y') ◁ h ≫
           (α_ X' A' Y').hom ▷ Z' =
         (α_ X A Y).hom ▷ Z ≫ (f ▷ (A ⊗ Y)) ▷ Z ≫ (X' ◁ (x ⊗ₘ g)) ▷ Z ≫ (X' ⊗ (A' ⊗ Y')) ◁ h
       simp [tensorHom_def]
     balancingSnd_naturality := fun {X X' Y Y' A A' Z Z'} f g y h => by
       change (f ▷ (Y ⊗ A)) ▷ Z ≫ (X' ◁ (g ⊗ₘ y)) ▷ Z ≫ (X' ⊗ (Y' ⊗ A')) ◁ h ≫
           (α_ X' Y' A').inv ▷ Z' ≫ (α_ (X' ⊗ Y') A' Z').hom =
         ((α_ X Y A).inv ▷ Z ≫ (α_ (X ⊗ Y) A Z).hom) ≫ (f ▷ Y) ▷ (A ⊗ Z) ≫
           (X' ◁ g) ▷ (A ⊗ Z) ≫ (X' ⊗ Y') ◁ (y ⊗ₘ h)
       simp [tensorHom_def]
     pentagonFst := fun X A A' Y Z => by
       change ((α_ X A A').inv ▷ Y) ▷ Z ≫ (α_ (X ⊗ A) A' Y).hom ▷ Z ≫
         (α_ X A (A' ⊗ Y)).hom ▷ Z = (α_ X (A ⊗ A') Y).hom ▷ Z ≫ (X ◁ (α_ A A' Y).hom) ▷ Z
       monoidal
     pentagonSnd := fun X Y A A' Z => by
       change (X ◁ (α_ Y A A').inv) ▷ Z ≫
           ((α_ X (Y ⊗ A) A').inv ▷ Z ≫ (α_ (X ⊗ (Y ⊗ A)) A' Z).hom) ≫
             (α_ X Y A).inv ▷ (A' ⊗ Z) ≫ (α_ (X ⊗ Y) A (A' ⊗ Z)).hom =
         ((α_ X Y (A ⊗ A')).inv ▷ Z ≫ (α_ (X ⊗ Y) (A ⊗ A') Z).hom) ≫ (X ⊗ Y) ◁ (α_ A A' Z).hom
       monoidal
     triangleFst := fun X Y Z => by
       change (α_ X (𝟙_ V) Y).hom ▷ Z ≫ (X ◁ (λ_ Y).hom) ▷ Z = ((ρ_ X).hom ▷ Y) ▷ Z
       monoidal
     triangleSnd := fun X Y Z => by
       change ((α_ X Y (𝟙_ V)).inv ▷ Z ≫ (α_ (X ⊗ Y) (𝟙_ V) Z).hom) ≫ (X ⊗ Y) ◁ (λ_ Z).hom =
         (X ◁ (ρ_ Y).hom) ▷ Z
       monoidal
     consistency := fun X A Y B Z => by
       change (α_ X A (Y ⊗ B)).hom ▷ Z ≫ (X ◁ (α_ A Y B).inv) ▷ Z ≫
           (α_ X (A ⊗ Y) B).inv ▷ Z ≫ (α_ (X ⊗ (A ⊗ Y)) B Z).hom =
         ((α_ (X ⊗ A) Y B).inv ▷ Z ≫ (α_ ((X ⊗ A) ⊗ Y) B Z).hom) ≫ (α_ X A Y).hom ▷ (B ⊗ Z)
       monoidal }, Iso.refl _,
    fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end tensorTriple

section twisted

attribute [local instance] trivialLeftAction trivialRightAction

variable {k : Type w} [Field k] {G H : Type (w + 1)} [Monoid G] [Monoid H]

/-- A scalar that acts on the one-dimensional vector space as the identity is `1`. -/
theorem eq_one_of_smul_id_unit {a : k}
    (h : a • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = 𝟙 (𝟙_ (FGModuleCat.{w} k))) : a = 1 := by
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k) =>
    f.hom.hom (1 : k)) h
  change a • (1 : k) = (1 : k) at h1
  simpa using h1

/-- Let two monoids `G` and `H` act trivially on finite-dimensional vector spaces, where the middle
associator of the bimodule category in the middle is multiplication by `γ g h`.  The tensor product
of three vector spaces can be given the structure of a completely balanced functor only if `γ` is
trivial: the two balancings are numbers, which commute, whereas they would have to commute up to
`γ g h`. -/
theorem exists_tensorTriple_twisted_iff (γ : G →* H →* kˣ) :
    (letI := bimodule (FGModuleCat.{w} k) γ
     ∃ F : CompletelyBalancedFunctor k (DiscreteIn.{w + 1} G) (DiscreteIn.{w + 1} H)
       (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k),
       Nonempty (F.functor ≅ tensorTriple (FGModuleCat.{w} k))) ↔ γ = 1 := by
  let _ := bimodule (FGModuleCat.{w} k) γ
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    ext g h
    let I := 𝟙_ (FGModuleCat.{w} k)
    let X := ((F.functor.obj I).obj I).obj I
    let b₁ : X ≅ X := F.balancingFst I (DiscreteIn.mk g) I I
    let b₂ : X ≅ X := F.balancingSnd I I (DiscreteIn.mk h) I
    let ε : X ≅ I := ((e.app I).app I).app I ≪≫ whiskerRightIso (ρ_ I) I ≪≫ ρ_ I
    have comm : b₁.hom ≫ b₂.hom = b₂.hom ≫ b₁.hom := by
      have := MonoidBimodules.unit_end_comm (ε.inv ≫ b₁.hom ≫ ε.hom) (ε.inv ≫ b₂.hom ≫ ε.hom)
      simpa using this
    have cons := F.consistency I (DiscreteIn.mk g) I (DiscreteIn.mk h) I
    have lin : ((F.functor.obj I).map (scalar (γ g h) I).inv).app I =
        (((γ g h)⁻¹ : kˣ) : k) • 𝟙 X := by
      have := ((F.isRightExactBilinear I).2 I).2.1
      exact (((F.functor.obj I).flip.obj I).map_smul _ _).trans
        (congrArg _ (((F.functor.obj I).flip.obj I).map_id I))
    change b₁.hom ≫ ((F.functor.obj I).map (scalar (γ g h) I).inv).app I ≫ b₂.hom =
      b₂.hom ≫ b₁.hom at cons
    rw [lin, ← comm, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at cons
    have unit := congrArg (fun t => ε.inv ≫ (t ≫ b₂.inv ≫ b₁.inv) ≫ ε.hom) cons
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id] at unit
    have := inv_eq_one.1 (Units.ext (eq_one_of_smul_id_unit unit))
    rw [this, MonoidHom.one_apply, MonoidHom.one_apply]
  · rintro rfl
    have hT : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} k)) :=
      isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory
    exact ⟨{
      functor := tensorTriple _
      isRightExactLinear := isRightExactLinear_tensorTriple hT
      isRightExactBilinear := isRightExactBilinear_tensorTriple_obj hT
      balancingFst := fun X g Y Z => Iso.refl _
      balancingSnd := fun X Y h Z => Iso.refl _
      balancingFst_naturality := fun {X X' g g' Y Y' Z Z'} f x y z => by
        change (f ▷ Y) ▷ Z ≫ (X' ◁ y) ▷ Z ≫ (X' ⊗ Y') ◁ z ≫ 𝟙 _ =
          𝟙 _ ≫ (f ▷ Y) ▷ Z ≫ (X' ◁ y) ▷ Z ≫ (X' ⊗ Y') ◁ z
        rw [Category.comp_id, Category.id_comp]
      balancingSnd_naturality := fun {X X' Y Y' h h' Z Z'} f y x z => by
        change (f ▷ Y) ▷ Z ≫ (X' ◁ y) ▷ Z ≫ (X' ⊗ Y') ◁ z ≫ 𝟙 _ =
          𝟙 _ ≫ (f ▷ Y) ▷ Z ≫ (X' ◁ y) ▷ Z ≫ (X' ⊗ Y') ◁ z
        rw [Category.comp_id, Category.id_comp]
      pentagonFst := fun X g g' Y Z => by
        change (𝟙 X ▷ Y) ▷ Z ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ 𝟙 Y) ▷ Z
        simp
      pentagonSnd := fun X Y h h' Z => by
        change (X ◁ 𝟙 Y) ▷ Z ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (X ⊗ Y) ◁ 𝟙 Z
        simp
      triangleFst := fun X Y Z => by
        change 𝟙 _ ≫ (X ◁ 𝟙 Y) ▷ Z = (𝟙 X ▷ Y) ▷ Z
        simp
      triangleSnd := fun X Y Z => by
        change 𝟙 _ ≫ (X ⊗ Y) ◁ 𝟙 Z = (X ◁ 𝟙 Y) ▷ Z
        simp
      consistency := fun X g Y h Z => by
        change 𝟙 _ ≫ (X ◁ (scalar (1 : kˣ) Y).inv) ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp [scalar] }, ⟨Iso.refl _⟩⟩

end twisted

end Published3.CompletelyBalancedSanity
