import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Invariants
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Logic.Equiv.Basic

open CategoryTheory Limits Opposite MonoidalCategory Simplicial
open scoped CategoryTheory.Bicategory

noncomputable section

namespace InvariantsSanity

/-- The coaction comonad `X ↦ X ⊗ k^K = (K → X)` of the finite group `K = Perm Bool` on `Type`
(`K`-sets), with `δ φ = (g, h) ↦ φ (h g)`, `ε φ = φ 1` and the point `x ↦ (g ↦ x)` (Zhu, §5.5,
p. 76; the formula of the source's `C = Vect_E` on `Type`). -/
def permCoaction : CoactionComonad Type where
  obj X := Equiv.Perm Bool → X
  map f := TypeCat.ofHom fun φ g => f (φ g)
  ε := { app _ := TypeCat.ofHom fun φ => φ 1 }
  δ := { app _ := TypeCat.ofHom fun φ g h => φ (h * g) }
  point := { app _ := TypeCat.ofHom fun x _ => x }
  coassoc _ := by ext φ g; funext h k; exact congrArg φ (mul_assoc k h g)
  left_counit _ := by ext φ; exact funext fun h => congrArg φ (mul_one h)
  right_counit _ := by ext φ g; exact congrArg φ (one_mul g)
  point_ε _ := rfl
  point_δ _ := rfl

/-- `Bool` with `Perm Bool` acting tautologically, `b ↦ (g ↦ g b)`. -/
def boolRep : permCoaction.Coalgebra where
  A := Bool
  a := TypeCat.ofHom fun b g => g b
  counit := rfl
  coassoc := rfl

/-- `Option Bool` with `Perm Bool` acting on `some _` and fixing `none`. -/
def optionRep : permCoaction.Coalgebra where
  A := Option Bool
  a := TypeCat.ofHom fun o g => o.map g
  counit := by ext o; cases o <;> rfl
  coassoc := by ext o; cases o <;> rfl

/-- An invariant vector of a `Perm Bool`-representation is fixed by the swap. -/
theorem swap_fixed (M : permCoaction.Coalgebra) (x : permCoaction.invariants M) :
    M.a (equalizer.ι M.a (permCoaction.point.app M.A) x) (Equiv.swap false true) =
      equalizer.ι M.a (permCoaction.point.app M.A) x := by
  have h := congrArg (fun m => m x) (equalizer.condition M.a (permCoaction.point.app M.A))
  simp only [types_comp_apply] at h
  exact congrFun h (Equiv.swap false true)

/-- `Bool` with the tautological action of `Perm Bool` has no invariants. -/
theorem invariants_boolRep_isEmpty : IsEmpty (permCoaction.invariants boolRep) :=
  ⟨fun x => by
    have h := swap_fixed boolRep x
    revert h
    generalize equalizer.ι boolRep.a (permCoaction.point.app boolRep.A) x = b
    cases b
    · exact fun h => absurd (show Equiv.swap false true false = false from h) (by decide)
    · exact fun h => absurd (show Equiv.swap false true true = true from h) (by decide)⟩

/-- The invariants of `Option Bool` are exactly `none`: every invariant maps to `none`, and one
exists. -/
theorem invariants_optionRep :
    (∀ x : permCoaction.invariants optionRep,
      equalizer.ι optionRep.a (permCoaction.point.app optionRep.A) x = none) ∧
      Nonempty (permCoaction.invariants optionRep) := by
  refine ⟨fun x => ?_, ⟨equalizer.lift (TypeCat.ofHom fun _ : PUnit => (none : Option Bool))
    (by ext; rfl) PUnit.unit⟩⟩
  have h := swap_fixed optionRep x
  revert h
  generalize equalizer.ι optionRep.a (permCoaction.point.app optionRep.A) x = o
  rcases o with _ | b
  · intro; rfl
  · cases b
    · exact fun h =>
        absurd (show Option.map (Equiv.swap false true) (some false) = some false from h)
          (by decide)
    · exact fun h =>
        absurd (show Option.map (Equiv.swap false true) (some true) = some true from h)
          (by decide)

/-- The invariants of a trivial representation are everything: `M^K → M` is an isomorphism. -/
theorem invariants_trivial_isIso {C : Type*} [Category C] [HasEqualizers C]
    (T : CoactionComonad C) (X : C) :
    IsIso (equalizer.ι (T.trivial.obj X).a (T.point.app X) : T.invariants (T.trivial.obj X) ⟶ X) :=
  equalizer.ι_of_self (T.point.app X)

/-- The tensor product of two trivial representations is the trivial representation of the
tensor product: its diagonal coaction is the point of `X ⊗ Y`. -/
theorem tensor_trivial_a {C : Type*} [Category C] [MonoidalCategory C] (T : CoactionComonad C)
    [T.Diagonal] (X Y : C) :
    ((T.trivial.obj X ⊗ T.trivial.obj Y).a : X ⊗ Y ⟶ T.obj (X ⊗ Y)) = T.point.app (X ⊗ Y) := by
  show (T.point.app X ⊗ₘ T.point.app Y) ≫ Functor.LaxMonoidal.μ T.toFunctor X Y = _
  rw [← NatTrans.IsMonoidal.tensor, Functor.LaxMonoidal.id_μ, Category.id_comp]

/-- The unit of `Rep(K, C)` is the trivial representation on `𝟙_ C`. -/
theorem tensorUnit_a {C : Type*} [Category C] [MonoidalCategory C] (T : CoactionComonad C)
    [T.Diagonal] : ((𝟙_ T.Coalgebra).a : 𝟙_ C ⟶ T.obj (𝟙_ C)) = T.point.app (𝟙_ C) := by
  show Functor.LaxMonoidal.ε T.toFunctor = _
  rw [← NatTrans.IsMonoidal.unit (τ := T.point), Functor.LaxMonoidal.id_ε, Category.id_comp]

/-- `(K → X) × (K → Y) → (K → X × Y)`, `(φ, ψ) ↦ g ↦ (φ g, ψ g)`, the multiplication of
`k^K` on `K`-sets. -/
instance permCoactionLaxMonoidal : permCoaction.toFunctor.LaxMonoidal where
  ε := TypeCat.ofHom fun _ _ => PUnit.unit
  μ _ _ := TypeCat.ofHom fun p g => (p.1 g, p.2 g)
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

/-- The diagonal structure of `K`-sets (`ε`, `δ` and the point are monoidal). -/
instance permDiagonal : permCoaction.Diagonal where
  isMonoidal_ε := { unit := rfl, tensor _ _ := rfl }
  isMonoidal_δ := { unit := rfl, tensor _ _ := rfl }
  isMonoidal_point := { unit := rfl, tensor _ _ := rfl }

/-- The swap acts on `Bool ⊗ Bool` diagonally: `(false, true) ↦ (true, false)`. -/
theorem tensor_boolRep_swap :
    (boolRep ⊗ boolRep).a ((false, true) : Bool × Bool) (Equiv.swap false true) = (true, false) :=
  rfl

/-- `Bool ⊗ Bool` with the diagonal action is non-empty but has no invariants. -/
theorem invariants_tensor_boolRep :
    Nonempty (boolRep ⊗ boolRep).A ∧ IsEmpty (permCoaction.invariants (boolRep ⊗ boolRep)) :=
  ⟨⟨((false, false) : Bool × Bool)⟩, ⟨fun x => by
    have h := swap_fixed (boolRep ⊗ boolRep) x
    revert h
    generalize equalizer.ι (boolRep ⊗ boolRep).a
      (permCoaction.point.app (boolRep ⊗ boolRep).A) x = p
    rcases (p : Bool × Bool) with ⟨b, b'⟩
    intro h
    have h₁ : Equiv.swap false true b = b := congrArg Prod.fst h
    cases b <;> exact absurd h₁ (by decide)⟩⟩

/-- A lifted trivial representation is trivial: `L(X, point) = (F X, point)`. -/
theorem liftData_functor_trivial {C D : Type*} [Category C] [Category D]
    {T : CoactionComonad C} {T' : CoactionComonad D} {F : C ⥤ D} (L : T.LiftData T' F) (X : C) :
    ((L.functor.obj (T.trivial.obj X)).a : F.obj X ⟶ T'.obj (F.obj X)) =
      T'.point.app (F.obj X) :=
  L.app_point X

/-- The functor `X ↦ Option X` on `Type`. -/
def optionFunctor : Type ⥤ Type where
  obj := Option
  map f := TypeCat.ofHom (Option.map f)
  map_id _ := by ext o; cases o <;> rfl
  map_comp _ _ := by ext o; cases o <;> rfl

/-- `Option (K → X) → (K → Option X)`, `none ↦ (g ↦ none)`, `some φ ↦ (g ↦ some (φ g))`,
lifting `Option` to `K`-sets. -/
def optionLift : permCoaction.LiftData permCoaction optionFunctor where
  τ :=
    { app _ := TypeCat.ofHom fun o g => o.map fun φ => φ g
      naturality _ _ _ := by ext o; cases o <;> rfl }
  app_ε _ := by ext o; cases o <;> rfl
  app_δ _ := by ext o; funext g h; cases o <;> rfl
  app_point _ := by ext o; funext g; cases o <;> rfl

/-- The lift of `Bool` along `Option` is `Option Bool` with `Perm Bool` acting on `some _` and
fixing `none`: its coaction is that of `optionRep`. -/
theorem liftData_option_boolRep :
    ((optionLift.functor.obj boolRep).a : Option Bool → Equiv.Perm Bool → Option Bool) =
      (optionRep.a : Option Bool → Equiv.Perm Bool → Option Bool) := by
  funext o g; cases o <;> rfl

/-- The lift of `Bool` along `Option` acts on `some _`: the swap sends `some false` to
`some true`; and it has an invariant (`none`), while `Bool` itself has none. -/
theorem liftData_option_boolRep_swap :
    (optionLift.functor.obj boolRep).a (some false : Option Bool) (Equiv.swap false true) =
        some true ∧
      Nonempty (permCoaction.invariants (optionLift.functor.obj boolRep)) :=
  ⟨rfl, ⟨equalizer.lift (TypeCat.ofHom fun _ : PUnit => (none : Option Bool))
    (by ext; rfl) PUnit.unit⟩⟩

/-- The functor `X ↦ (Bool → X)` (`X ↦ X × X`) on `Type`; it preserves the finite power
`K → -`. -/
def boolPiFunctor : Type ⥤ Type where
  obj X := Bool → X
  map f := TypeCat.ofHom fun φ b => f (φ b)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The lift of `X ↦ (Bool → X)` to `K`-sets along the canonical
`τ : (Bool → (K → X)) → (K → (Bool → X))`, `φ ↦ g ↦ b ↦ φ b g`, an isomorphism
(`boolPiLift_isIso`) (Zhu, §5.5, p. 76: `F` additive, so `F(M ⊗ O(K)) ≅ F(M) ⊗ O(K)`; on `K`-sets,
`F` preserves `K → -`). -/
def boolPiLift : permCoaction.LiftData permCoaction boolPiFunctor where
  τ := { app _ := TypeCat.ofHom fun φ g b => φ b g }
  app_ε _ := rfl
  app_δ _ := rfl
  app_point _ := rfl

/-- The comparison `τ` of `boolPiLift` is invertible, with inverse `ψ ↦ b ↦ g ↦ ψ g b`. -/
theorem boolPiLift_isIso : IsIso boolPiLift.τ := by
  have (X : Type) : IsIso (boolPiLift.τ.app X) :=
    ⟨⟨TypeCat.ofHom fun ψ b g => ψ g b, rfl, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The lift of `Bool` along `X ↦ (Bool → X)` is `Bool → Bool` with `Perm Bool` acting by
postcomposition: the swap sends `id` to the swap. -/
theorem boolPiLift_boolRep_swap :
    (boolPiLift.functor.obj boolRep).a (fun b : Bool => b) (Equiv.swap false true) =
      fun b => Equiv.swap false true b :=
  rfl

/-- The lift of `Bool` along `X ↦ (Bool → X)` is non-empty and has no invariants. -/
theorem invariants_boolPiLift_boolRep_isEmpty :
    Nonempty (boolPiLift.functor.obj boolRep).A ∧
      IsEmpty (permCoaction.invariants (boolPiLift.functor.obj boolRep)) :=
  ⟨⟨fun b : Bool => b⟩, ⟨fun x => by
    have h := swap_fixed (boolPiLift.functor.obj boolRep) x
    revert h
    generalize equalizer.ι (boolPiLift.functor.obj boolRep).a
      (permCoaction.point.app (boolPiLift.functor.obj boolRep).A) x = φ
    intro h
    have h₁ : Equiv.swap false true (φ false) = φ false :=
      congrArg (fun ψ : Bool → Bool => ψ false) h
    revert h₁
    cases φ false <;> decide⟩⟩

/-- `(K → M) × (K → V) → (K → M × V)`, `(φ, ψ) ↦ g ↦ (φ g, ψ g)`, the multiplication of
`k^K`, for `Type` acting on itself by `×` (Zhu, §5.5, p. 76, on `K`-sets). -/
instance permRightActionCompat : permCoaction.RightActionCompat permCoaction where
  μ _ _ := TypeCat.ofHom fun p g => (p.1 g, p.2 g)
  μ_natural _ _ := rfl
  μ_ε _ _ := rfl
  μ_δ _ _ := rfl
  point_μ _ _ := rfl

/-- A trivial representation tensored with a trivial `K`-representation is trivial: the coaction
of `X ⊙ᵣ V` is the point. -/
theorem actionCoalgebra_trivial_a {C 𝒱 : Type*} [Category C] [Category 𝒱] [MonoidalCategory 𝒱]
    [MonoidalCategory.MonoidalRightAction 𝒱 C] (T : CoactionComonad C) (T₀ : CoactionComonad 𝒱)
    [T.RightActionCompat T₀] (X : C) (V : 𝒱) :
    (T.actionCoalgebra T₀ (T.trivial.obj X) (T₀.trivial.obj V)).a =
      T.point.app (MonoidalCategory.MonoidalRightAction.actionObj X V) :=
  CoactionComonad.RightActionCompat.point_μ X V

/-- On `K`-sets, `X ⊗ V` for trivial `X` and `V` is the trivial representation of `X × V`. -/
theorem actionCoalgebra_trivial_perm (X V : Type) :
    ((permCoaction.actionCoalgebra permCoaction (permCoaction.trivial.obj X)
        (permCoaction.trivial.obj V)).a : X × V ⟶ permCoaction.obj (X × V)) =
      permCoaction.point.app (X × V) :=
  rfl

/-- The swap acts on `X ⊗ Bool` (`X = Bool` trivial) through the `K`-representation `Bool`:
`(false, false) ↦ (false, true)`. -/
theorem actionCoalgebra_trivial_boolRep_swap :
    (permCoaction.actionCoalgebra permCoaction (permCoaction.trivial.obj Bool) boolRep).a
      ((false, false) : Bool × Bool) (Equiv.swap false true) = (false, true) :=
  rfl

/-- `Bool ⊗ V` for the trivial `K`-representation `V = Bool` is non-empty and has no invariants:
the swap moves the `Bool` factor. -/
theorem invariants_actionCoalgebra_boolRep_trivial :
    Nonempty (permCoaction.trivial.obj Bool).A ∧
      IsEmpty (permCoaction.invariants
        (permCoaction.actionCoalgebra permCoaction boolRep (permCoaction.trivial.obj Bool))) :=
  ⟨⟨false⟩, ⟨fun x => by
    have h := swap_fixed
      (permCoaction.actionCoalgebra permCoaction boolRep (permCoaction.trivial.obj Bool)) x
    revert h
    generalize equalizer.ι
      (permCoaction.actionCoalgebra permCoaction boolRep (permCoaction.trivial.obj Bool)).a
      (permCoaction.point.app
        (permCoaction.actionCoalgebra permCoaction boolRep (permCoaction.trivial.obj Bool)).A)
        x = p
    rcases (p : Bool × Bool) with ⟨b, b'⟩
    intro h
    have h₁ : Equiv.swap false true b = b := congrArg Prod.fst h
    cases b <;> exact absurd h₁ (by decide)⟩⟩

/-- The nerve of the pair groupoid `X × X ⇉ X`, `[n] ↦ X^{n+1}` (Čech nerve of `X → pt`). -/
def pairNerve (X : Type) : SimplicialObject Type where
  obj n := Fin (n.unop.len + 1) → X
  map f := TypeCat.ofHom fun s => s ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `X ↦ Set X`, ordered by inclusion, with preimages. -/
def setSheaf : Typeᵒᵖ ⥤ Cat.{0, 0} where
  obj X := Cat.of (Set X.unop)
  map f := (Monotone.functor (f := fun S : Set _ => (fun x => f.unop x) ⁻¹' S)
    fun _ _ h => Set.preimage_mono h).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cosimplicial category `Set(X^{•+1})` of the pair groupoid on `Bool`. -/
abbrev pairSets : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{0, 0} :=
  (pairNerve Bool).rightOp.toPseudofunctor.comp setSheaf.toPseudofunctor'

/-- The subset `{true}` of `Bool` is not invariant under the pair groupoid of `Bool`: no object of
`Set(Bool)^G` has underlying subset `{s | s 0 = true}`. -/
theorem invariantsCategory_pairSets_ne (K : Pseudofunctor.invariantsCategory pairSets) :
    (K.obj.obj ⦋0⦌ : Set (Fin 1 → Bool)) ≠ {s | s 0 = true} := by
  intro h
  have e : ∀ i : Fin 2, (fun s : Fin 2 → Bool => s ∘ (SimplexCategory.δ i).toOrderHom) ⁻¹'
      (K.obj.obj ⦋0⦌ : Set (Fin 1 → Bool)) = (K.obj.obj ⦋1⦌ : Set (Fin 2 → Bool)) := fun i => by
    exact le_antisymm (@leOfHom (Set (Fin 2 → Bool)) _ _ _ (K.obj.map (SimplexCategory.δ i)))
      (@leOfHom (Set (Fin 2 → Bool)) _ _ _ (K.property (SimplexCategory.δ i)).out.choose)
  have key := (e 0).trans (e 1).symm
  rw [h] at key
  have hk : (![false, true] ∘ (SimplexCategory.δ (0 : Fin 2)).toOrderHom) 0 = true ↔
      (![false, true] ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom) 0 = true :=
    Iff.of_eq (congrArg (fun S : Set (Fin 2 → Bool) => ![false, true] ∈ S) key)
  revert hk
  decide

/-- The whole set is invariant: `Set(Bool)^G` has an object with underlying subset `univ`. -/
theorem invariantsCategory_pairSets_univ :
    ∃ K : Pseudofunctor.invariantsCategory pairSets,
      (Pseudofunctor.invariantsForget pairSets).obj K = (Set.univ : Set (Fin 1 → Bool)) :=
  ⟨⟨{ obj n := (Set.univ : Set (Fin (n.len + 1) → Bool))
      map {_ j} _ := @homOfLE (Set (Fin (j.len + 1) → Bool)) _ _ _ (Set.subset_univ _)
      map_id _ := rfl
      map_comp _ _ := rfl },
    fun _ j _ => ⟨⟨@homOfLE (Set (Fin (j.len + 1) → Bool)) _ _ _ (Set.subset_univ _), rfl, rfl⟩⟩⟩,
    rfl⟩

/-- The forgetful functor `Set(Bool)^G ⥤ Set(Bool)` is the evaluation at `[0]`, on the nose. -/
theorem invariantsForget_obj (K : Pseudofunctor.invariantsCategory pairSets) :
    (Pseudofunctor.invariantsForget pairSets).obj K = K.obj.obj ⦋0⦌ :=
  rfl

/-- For the pair groupoid of `Bool`, `{true}` is not an equivariant subset. -/
theorem equivariantCategory_pair_ne
    (K : Pseudofunctor.equivariantCategory setSheaf.toPseudofunctor' (pairNerve Bool)) :
    (K.obj.obj ⦋0⦌ : Set (Fin 1 → Bool)) ≠ {s | s 0 = true} :=
  invariantsCategory_pairSets_ne K

/-- For the trivial groupoid `Bool ⇉ Bool` (constant nerve), every subset is equivariant. -/
theorem equivariantCategory_trivial (S : Set Bool) :
    ∃ K : Pseudofunctor.equivariantCategory setSheaf.toPseudofunctor'
      ((Functor.const SimplexCategoryᵒᵖ).obj Bool), (K.obj.obj ⦋0⦌ : Set Bool) = S :=
  ⟨⟨{ obj _ := S
      map _ := @homOfLE (Set Bool) _ _ _ fun _ hx => hx
      map_id _ := rfl
      map_comp _ _ := rfl },
    fun _ _ _ => ⟨⟨@homOfLE (Set Bool) _ _ _ fun _ hx => hx, rfl, rfl⟩⟩⟩, rfl⟩

/-- `X ↦ Discrete (X → ℤˣ)`, with precomposition. -/
def unitsSheaf : Typeᵒᵖ ⥤ Cat.{0, 0} where
  obj X := Cat.of (Discrete (X.unop → ℤˣ))
  map f := Functor.toCatHom
    { obj φ := Discrete.mk fun x => φ.as (f.unop x)
      map h := ⟨⟨congrArg (fun φ x => φ (f.unop x)) (Discrete.eq_of_hom h)⟩⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointwise product on `Discrete (X → ℤˣ)`. -/
abbrev unitsSheafMonoidalObj (X : Type) : MonoidalCategory (unitsSheaf.obj (op X)) :=
  Discrete.monoidal (M := X → ℤˣ)

/-- The pointwise product on `Discrete (X → ℤˣ)`, on the pseudofunctor. -/
abbrev unitsSheafMonoidal (X : Type) :
    MonoidalCategory (unitsSheaf.toPseudofunctor'.obj ⟨op X⟩) :=
  unitsSheafMonoidalObj X

attribute [local instance] unitsSheafMonoidal

/-- The character `ℰ(a → b) = a⁻¹ b` of the pair groupoid of `ℤˣ`. -/
def pairCharacter : Discrete ((Fin 2 → ℤˣ) → ℤˣ) :=
  Discrete.mk fun t => (t 0)⁻¹ * t 1

/-- The twisting object `L_θ` of the pair groupoid of `ℤˣ` is `ℰ` along the edge `s₀ → s_{θ(0)}`:
`L_θ(s) = s₀⁻¹ s_{θ(0)}`. -/
theorem nervePullback_twistEdge_pairCharacter {m n : SimplexCategory} (θ : m ⟶ n)
    (s : Fin (n.len + 1) → ℤˣ) :
    Discrete.as ((Pseudofunctor.nervePullback unitsSheaf.toPseudofunctor' (pairNerve ℤˣ)
        (Pseudofunctor.twistEdge θ)).obj
      (pairCharacter : unitsSheaf.toPseudofunctor'.obj ⟨op ((pairNerve ℤˣ).obj (op ⦋1⦌))⟩)) s =
      (s 0)⁻¹ * s (θ.toOrderHom 0) :=
  rfl

/-- Two morphisms of a discrete category are equal. -/
macro "discreteHom_ext" : term => `(by apply ULift.ext; exact Subsingleton.elim _ _)

/-- Precomposition `Discrete (X → ℤˣ) ⥤ Discrete (Y → ℤˣ)` is (strictly) monoidal. -/
instance unitsSheafMapMonoidal {X Y : Type} (f : X ⟶ Y) :
    (unitsSheaf.toPseudofunctor'.map f.op.toLoc).toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := discreteHom_ext
      μIso_hom_natural_right _ _ := discreteHom_ext
      associativity _ _ _ := discreteHom_ext
      left_unitality _ := discreteHom_ext
      right_unitality _ := discreteHom_ext }

/-- The `ℰ`-twist of `Discrete(ℤˣ^{(ℤˣ)^{•+1}})`: the pair groupoid of `ℤˣ` twisted by the
character `ℰ(a → b) = a⁻¹ b`, multiplicative on the nose (`(a⁻¹ b)(b⁻¹ c) = a⁻¹ c`, `a⁻¹ a = 1`)
(Gaitsgory, §5.6.1, with `D(X) = Discrete (X → ℤˣ)`, `ℰ` in place of `χ^* exp`). -/
def pairTwist : Pseudofunctor.CosimplicialTwist unitsSheaf.toPseudofunctor' (pairNerve ℤˣ)
    (pairCharacter : unitsSheaf.toPseudofunctor'.obj ⟨op ((pairNerve ℤˣ).obj (op ⦋1⦌))⟩) where
  mul := eqToIso (Discrete.ext (funext fun s => by
    show (s 0)⁻¹ * s 2 = (s 0)⁻¹ * s 1 * ((s 1)⁻¹ * s 2)
    rw [mul_assoc, mul_inv_cancel_left]))
  unit := eqToIso (Discrete.ext (funext fun s => inv_mul_cancel (s 0)))
  assoc _ _ _ _ := discreteHom_ext
  unit_left _ _ := discreteHom_ext
  unit_right _ _ := discreteHom_ext

/-- The constant function `1` is not `ℰ`-twisted equivariant (it is untwisted equivariant). -/
theorem twistedEquivariantCategory_ne_one
    (K : Pseudofunctor.twistedEquivariantCategory pairTwist) :
    (K.obj.obj ⦋0⦌ : Discrete ((Fin 1 → ℤˣ) → ℤˣ)) ≠ Discrete.mk fun _ => 1 := by
  intro h
  have e : ∀ i : Fin 2, ((pairTwist.cat.map (SimplexCategory.δ i).toLoc).toFunctor.obj
      (K.obj.obj ⦋0⦌) : Discrete ((Fin 2 → ℤˣ) → ℤˣ)) = K.obj.obj ⦋1⦌ := fun i =>
    Discrete.ext (Discrete.eq_of_hom (K.obj.map (SimplexCategory.δ i)))
  have key := congrFun (congrArg Discrete.as ((e 0).trans (e 1).symm)) ![1, -1]
  rw [h] at key
  revert key
  decide

/-- The function `a ↦ a⁻¹` is `ℰ`-twisted equivariant. -/
theorem twistedEquivariantCategory_inv :
    ∃ K : Pseudofunctor.twistedEquivariantCategory pairTwist,
      (K.obj.obj ⦋0⦌ : Discrete ((Fin 1 → ℤˣ) → ℤˣ)) = Discrete.mk fun s => (s 0)⁻¹ :=
  ⟨⟨{ obj n := (Discrete.mk fun s => (s 0)⁻¹ : Discrete ((Fin (n.len + 1) → ℤˣ) → ℤˣ))
      map {_ n} _ := ⟨⟨funext fun (s : Fin (n.len + 1) → ℤˣ) => mul_inv_cancel_right (s 0)⁻¹ _⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl },
    fun _ n _ => ⟨⟨⟨⟨(funext fun (s : Fin (n.len + 1) → ℤˣ) =>
      mul_inv_cancel_right (s 0)⁻¹ _).symm⟩⟩, rfl, rfl⟩⟩⟩, rfl⟩

/-- `X ↦ (X → Type)`, families of types and pointwise functions, with precomposition. -/
def familySheaf : Typeᵒᵖ ⥤ Cat.{0, 1} where
  obj X := Cat.of (X.unop → Type)
  map f := (Functor.pi' fun y => Pi.eval (fun _ : _ => Type) (f.unop y)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointwise (cartesian) product on `X → Type`, on the pseudofunctor. -/
abbrev familySheafMonoidal (X : Type) :
    MonoidalCategory (familySheaf.toPseudofunctor'.obj ⟨op X⟩) :=
  inferInstanceAs (MonoidalCategory (X → Type))

attribute [local instance] familySheafMonoidal

/-- Precomposition `(X → Type) ⥤ (Y → Type)` is monoidal. -/
instance familySheafMapMonoidal {X Y : Type} (f : X ⟶ Y) :
    (familySheaf.toPseudofunctor'.map f.op.toLoc).toFunctor.Monoidal :=
  inferInstanceAs (Functor.pi' fun x => Pi.eval (fun _ : Y => Type) (f x)).Monoidal

/-- The trivial twist `ℰ = 𝟙` (`χ = 0`) on the pair groupoid of `Bool`, with families of types as
coefficients and the canonical multiplicative structure `𝟙 ≅ 𝟙 ⊗ 𝟙`, `𝟙 ≅ 𝟙` (unitors and the
unit isomorphisms of the monoidal pullbacks). -/
def oneTwist : Pseudofunctor.CosimplicialTwist familySheaf.toPseudofunctor' (pairNerve Bool)
    (𝟙_ (familySheaf.toPseudofunctor'.obj ⟨op ((pairNerve Bool).obj (op ⦋1⦌))⟩)) where
  mul := (Functor.Monoidal.εIso _).symm ≪≫ (MonoidalCategory.leftUnitor _).symm ≪≫
    tensorIso (Functor.Monoidal.εIso _) (Functor.Monoidal.εIso _)
  unit := (Functor.Monoidal.εIso _).symm
  assoc _ _ _ _ := by funext; ext; rfl
  unit_left _ _ := by funext; ext; rfl
  unit_right _ _ := by funext; ext; rfl

/-- For `ℰ = 𝟙`, the constant family `Bool` (equivariant for the pair groupoid) is an object of
the twisted equivariant category: its structure maps `𝟙 ⊗ θ^* M → M` are the projections, and
the cocycle condition holds against the compositors built from `𝟙 ≅ 𝟙 ⊗ 𝟙`. -/
theorem twistedEquivariantCategory_one_const :
    ∃ K : Pseudofunctor.twistedEquivariantCategory oneTwist,
      (K.obj.obj ⦋0⦌ : (Fin 1 → Bool) → Type) = fun _ => Bool :=
  ⟨⟨{ obj n := (fun _ => Bool : (Fin (n.len + 1) → Bool) → Type)
      map _ := fun _ => TypeCat.ofHom Prod.snd
      map_id _ := by funext; ext; rfl
      map_comp _ _ := by funext; ext; rfl },
    fun _ _ _ => ⟨⟨fun _ => TypeCat.ofHom fun b => (PUnit.unit, b), by funext; ext; rfl,
      by funext; ext; rfl⟩⟩⟩,
    rfl⟩

/-- For `ℰ = 𝟙`, a family that is not equivariant for the pair groupoid of `Bool` (`PEmpty` over
`false`, `PUnit` over `true`) is not an object: `M_{y₀} ≅ 𝟙 ⊗ M_{y₁}` fails for `y₀ → y₁`. -/
theorem twistedEquivariantCategory_one_ne
    (K : Pseudofunctor.twistedEquivariantCategory oneTwist) :
    (K.obj.obj ⦋0⦌ : (Fin 1 → Bool) → Type) ≠ fun s => cond (s 0) PUnit PEmpty := by
  intro h
  have := K.property (SimplexCategory.δ (1 : Fin 2))
  have x : (K.obj.obj ⦋0⦌ : (Fin 1 → Bool) → Type)
      (![false, true] ∘ (SimplexCategory.δ (0 : Fin 2)).toOrderHom) :=
    cast (congrFun h _).symm PUnit.unit
  have y := (inv (K.obj.map (SimplexCategory.δ (1 : Fin 2)))) ![false, true]
    ((K.obj.map (SimplexCategory.δ (0 : Fin 2))) ![false, true] (PUnit.unit, x))
  exact PEmpty.elim (cast (congrFun h _) y.2)

end InvariantsSanity

end
