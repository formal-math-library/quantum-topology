import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Split

/-!
# Weights that absorb an object

A weight `U` on a complete family `J` of simple objects of a ribbon category is a formal colour
`∑ U s • J s`. It absorbs an object `A` if a line `A` taken apart from it and put together again
around an uncrossing is the colour with the inverse twist on `A`; this is what a slide of a line
coloured `A` over a component with this colour needs. The image
`∑ dim X • F X` of the colour of a spherical category under a pivotal functor `F` absorbs the image
of every object and every retract of one, in particular each of its own simple constituents.

## Main definitions

* `HandleCalculus.Absorbs`

## Main results

* `HandleCalculus.Absorbs.retract`, `HandleCalculus.absorbs_image`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.StateSum
open RibbonCategory (twist)

namespace HandleCalculus

universe w v u v' u' i i'

variable {k : Type w} [Field k] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [IsFiniteSemisimpleSpherical k D]
  {ι : Type i} [Fintype ι] [DecidableEq ι]

/-- The weight `U` on the family `J` absorbs the object `A`. -/
def Absorbs (J : ι → D) (U : ι → k) (A : D) : Prop :=
  ∀ c, qdim k (J c) • ∑ s, U s • ∑ j, splitCrossing (Module.finBasis k (J c ⟶ J s ⊗ A) j)
      (traceDual (Module.finBasis k (J c ⟶ J s ⊗ A)) j) =
    U c • J c ◁ (twist A).inv

variable {J : ι → D}

/-- The canonical element of a split crossing does not depend on the basis. -/
theorem sum_splitCrossing_eq {a b c : D} {μ₁ μ₂ : Type*} [Fintype μ₁] [DecidableEq μ₁]
    [Fintype μ₂] [DecidableEq μ₂] (B : Module.Basis μ₁ k (c ⟶ b ⊗ a))
    (B' : Module.Basis μ₂ k (c ⟶ b ⊗ a)) :
    ∑ j, splitCrossing (B j) (traceDual B j) = ∑ j, splitCrossing (B' j) (traceDual B' j) :=
  sum_apply_traceDual_eq (splitCrossingLinear (k := k) a b c) B B'

omit [DecidableEq ι] in
/-- The absorption may be read in any bases. -/
theorem Absorbs.sum_splitCrossing {U : ι → k} {A : D} (h : Absorbs J U A) (c : ι)
    {ν : ι → Type*} [∀ s, Fintype (ν s)] [∀ s, DecidableEq (ν s)]
    (B : ∀ s, Module.Basis (ν s) k (J c ⟶ J s ⊗ A)) :
    qdim k (J c) • ∑ s, U s • ∑ j, splitCrossing (B s j) (traceDual (B s) j) =
      U c • J c ◁ (twist A).inv := by
  rw [← h c]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  exact sum_splitCrossing_eq _ _

omit [RightRigidCategory D] [RibbonCategory D] [IsFiniteSemisimpleSpherical k D] [Preadditive D]
  [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- A morphism of the line slides from one vertex to the other. -/
theorem splitCrossing_whiskerRight {a b b' c : D} (δ : c ⟶ b ⊗ a) (f : b ⟶ b') (γ : b' ⊗ a ⟶ c) :
    splitCrossing (δ ≫ f ▷ a) γ = splitCrossing δ (f ▷ a ≫ γ) := by
  calc
    _ = 𝟙 _ ⊗≫ δ ▷ a ⊗≫ (f ▷ (a ⊗ a) ≫ b' ◁ (β_ a a).inv) ⊗≫ γ ▷ a ⊗≫ 𝟙 _ := by
      rw [splitCrossing]; monoidal
    _ = _ := by
      rw [← whisker_exchange, splitCrossing]; monoidal

omit [RightRigidCategory D] [RibbonCategory D] [IsFiniteSemisimpleSpherical k D] [Preadditive D]
  [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Morphisms of the outer line at both ends come to lie inside. -/
theorem whiskerLeft_comp_splitCrossing {a a' b c : D} (i : a' ⟶ a) (p : a ⟶ a')
    (δ : c ⟶ b ⊗ a) (γ : b ⊗ a ⟶ c) :
    c ◁ i ≫ splitCrossing δ γ ≫ c ◁ p = splitCrossing (δ ≫ b ◁ p) (b ◁ i ≫ γ) := by
  calc
    _ = 𝟙 _ ⊗≫ (c ◁ i ≫ δ ▷ a) ⊗≫ b ◁ (β_ a a).inv ⊗≫ (γ ▷ a ≫ c ◁ p) ⊗≫ 𝟙 _ := by
      rw [splitCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ δ ▷ a' ⊗≫ b ◁ (a ◁ i ≫ (β_ a a).inv ≫ a ◁ p) ⊗≫ γ ▷ a' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (γ)]; monoidal
    _ = 𝟙 _ ⊗≫ δ ▷ a' ⊗≫ b ◁ (p ▷ a' ≫ (β_ a' a').inv ≫ i ▷ a') ⊗≫ γ ▷ a' ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, ← whisker_exchange,
        BraidedCategory.braiding_inv_naturality_left_assoc]
    _ = _ := by
      rw [splitCrossing]; monoidal

omit [DecidableEq ι] in
/-- The absorption passes to retracts. -/
theorem Absorbs.retract {U : ι → k} {A A' : D} (h : Absorbs J U A) (i : A' ⟶ A) (p : A ⟶ A')
    (hip : i ≫ p = 𝟙 A') : Absorbs J U A' := fun c => by
  have hr : J c ◁ i ≫ J c ◁ (twist A).inv ≫ J c ◁ p = J c ◁ (twist A').inv := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    congr 1
    rw [← cancel_epi (twist A').hom, ← RibbonCategory.twist_naturality_assoc,
      Iso.hom_inv_id_assoc, hip, Iso.hom_inv_id]
  rw [← hr]
  have hA := congrArg (fun m => J c ◁ i ≫ m ≫ J c ◁ p) (h c)
  simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_splitCrossing] at hA
  rw [← hA]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  have e := sum_apply_traceDual_comp
    ((splitCrossingLinear (k := k) A' (J s) (J c)).compl₂ (Linear.leftComp k (J c) (J s ◁ i)))
    (Module.finBasis k (J c ⟶ J s ⊗ A)) (Module.finBasis k (J c ⟶ J s ⊗ A')) (J s ◁ p)
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = splitCrossing _ _
  rw [Linear.leftComp_apply, ← whiskerLeft_comp_assoc, hip, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A colour given by an object is the colour of its simple constituents. -/
theorem sum_splitCrossing_decompose (hJ : IsCompleteSimpleFamily k J) (A b c : D)
    {ν : Type*} [Fintype ν] [DecidableEq ν] (B : Module.Basis ν k (c ⟶ b ⊗ A)) :
    ∑ j, splitCrossing (B j) (traceDual B j) =
      ∑ s, (Module.finrank k (J s ⟶ b) : k) •
        ∑ j, splitCrossing (Module.finBasis k (c ⟶ J s ⊗ A) j)
          (traceDual (Module.finBasis k (c ⟶ J s ⊗ A)) j) := by
  let κ := Σ s, Fin (Module.finrank k (J s ⟶ b))
  let p : ∀ x : κ, b ⟶ J x.1 := fun x =>
    qdim k (J x.1) • traceDual (Module.finBasis k (J x.1 ⟶ b)) x.2
  let i : ∀ x : κ, J x.1 ⟶ b := fun x => Module.finBasis k (J x.1 ⟶ b) x.2
  have hone : ∑ x : κ, p x ≫ i x = 𝟙 b := by
    simp only [p, i, Linear.smul_comp]
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum]
    exact hJ.sum_qdim_smul_dual_comp b fun s => Module.finBasis k (J s ⟶ b)
  have hsplit : ∀ x : κ, i x ≫ p x = 𝟙 (J x.1) := by
    intro x
    have := hJ.hasScalarEnd x.1
    simp only [i, p]
    rw [Linear.comp_smul, basis_comp_traceDual, if_pos rfl, smul_smul,
      mul_inv_cancel₀ (qdim_ne_zero_of_hasScalarEnd (k := k) _), one_smul]
  calc
    _ = ∑ j, ∑ x : κ, splitCrossing (B j ≫ p x ▷ A) (i x ▷ A ≫ traceDual B j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← Category.id_comp (traceDual B j), ← id_whiskerRight, ← hone,
        sum_whiskerRight, Preadditive.sum_comp]
      refine (map_sum (splitCrossingLinear (k := k) A b c (B j)) _ _).trans ?_
      exact Finset.sum_congr rfl fun x _ => by
        show splitCrossing _ _ = _
        rw [comp_whiskerRight, Category.assoc, ← splitCrossing_whiskerRight]
    _ = ∑ x : κ, ∑ j, splitCrossing (Module.finBasis k (c ⟶ J x.1 ⊗ A) j)
          (traceDual (Module.finBasis k (c ⟶ J x.1 ⊗ A)) j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine ((sum_apply_traceDual_comp ((splitCrossingLinear (k := k) A (J x.1) c).compl₂
        (Linear.leftComp k c (i x ▷ A))) B (Module.finBasis k (c ⟶ J x.1 ⊗ A))
          (p x ▷ A)).symm.trans ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      show splitCrossing _ _ = _
      rw [Linear.leftComp_apply, ← comp_whiskerRight_assoc, hsplit, id_whiskerRight, Category.id_comp]
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun s _ => by
        rw [Nat.cast_smul_eq_nsmul]
        show (∑ _y : Fin (Module.finrank k (J s ⟶ b)),
          ∑ j, splitCrossing (Module.finBasis k (c ⟶ J s ⊗ A) j)
            (traceDual (Module.finBasis k (c ⟶ J s ⊗ A)) j)) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

section Image

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Canon.PivotalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
  {ι₀ : Type i'} [Fintype ι₀] [DecidableEq ι₀] {J₀ : ι₀ → C}

/-- The coefficients in the simple objects of the target of the image of the colour of the
dimensions of the source. -/
noncomputable def imageWeight (J₀ : ι₀ → C) (J : ι → D) (s : ι) : k :=
  ∑ x, qdim k (J₀ x) * (Module.finrank k (J s ⟶ F.obj (J₀ x)) : k)

omit [IsFiniteSemisimpleSpherical k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [Preadditive D] [Linear k D] [RightRigidCategory D] [RibbonCategory D] in
/-- A split crossing with morphisms above and below. -/
theorem splitCrossing_comp {a b c c' : D} (e : c' ⟶ c) (e' : c ⟶ c') (δ : c ⟶ b ⊗ a)
    (γ : b ⊗ a ⟶ c) :
    splitCrossing (e ≫ δ) (γ ≫ e') = e ▷ a ≫ splitCrossing δ γ ≫ e' ▷ a := by
  simp [splitCrossing]

/-- The image of the colour of the dimensions absorbs the image of every object. -/
theorem absorbs_image
    (hF : ∀ X : C, ∃ φ : F.obj (Xᘁ) ⟶ (F.obj X)ᘁ,
      φ ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
          μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F ∧
        F.obj X ◁ φ ≫ pivotalEvaluation (F.obj X) =
          μ F X Xᘁ ≫ F.map (pivotalEvaluation X) ≫ Functor.OplaxMonoidal.η F)
    (hJ₀ : IsCompleteSimpleFamily k J₀) (hJ : IsCompleteSimpleFamily k J) (a : C) :
    Absorbs J (imageWeight (k := k) F J₀ J) (F.obj a) := fun c => by
  have hcs := hJ.hasScalarEnd c
  let A := F.obj a
  let e := fun y => Module.finBasis k (J c ⟶ F.obj (J₀ y))
  let d := fun y x => Module.finBasis k (J₀ y ⟶ J₀ x ⊗ a)
  have h₁ : ∑ s, imageWeight (k := k) F J₀ J s • ∑ j,
      splitCrossing (Module.finBasis k (J c ⟶ J s ⊗ A) j)
        (traceDual (Module.finBasis k (J c ⟶ J s ⊗ A)) j) =
      ∑ x, qdim k (J₀ x) • ∑ j,
        splitCrossing (Module.finBasis k (J c ⟶ F.obj (J₀ x) ⊗ A) j)
          (traceDual (Module.finBasis k (J c ⟶ F.obj (J₀ x) ⊗ A)) j) := by
    simp only [sum_splitCrossing_decompose hJ A (F.obj _) (J c), imageWeight, Finset.sum_smul,
      Finset.smul_sum (r := qdim k (J₀ _)), smul_smul]
    exact Finset.sum_comm
  have h₂ : ∀ x, ∑ j, splitCrossing (Module.finBasis k (J c ⟶ F.obj (J₀ x) ⊗ A) j)
      (traceDual (Module.finBasis k (J c ⟶ F.obj (J₀ x) ⊗ A)) j) =
      ∑ y, qdim k (J₀ y) • ∑ i, ∑ l,
        e y l ▷ A ≫ splitCrossing (mapSplit F (d y x i)) (mapMerge F (traceDual (d y x) i)) ≫
          traceDual (e y) l ▷ A := by
    intro x
    set B := Module.finBasis k (J c ⟶ F.obj (J₀ x) ⊗ A)
    have hone : (∑ y, qdim k (J₀ y) • ∑ i,
        mapMerge F (traceDual (d y x) i) ≫ mapSplit F (d y x i)) =
        𝟙 (F.obj (J₀ x) ⊗ A) := by
      have := congrArg (fun m => μ F (J₀ x) a ≫ F.map m ≫ δ F (J₀ x) a)
        (hJ₀.sum_qdim_smul_dual_comp (J₀ x ⊗ a) fun y => d y x)
      simp only [Functor.map_sum, Functor.map_smul, Preadditive.sum_comp, Preadditive.comp_sum,
        Linear.smul_comp, Linear.comp_smul] at this
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ] at this
      simpa only [mapMerge_comp_mapSplit] using this
    calc
      _ = ∑ j, splitCrossing (B j) ((∑ y, qdim k (J₀ y) • ∑ i,
          mapMerge F (traceDual (d y x) i) ≫ mapSplit F (d y x i)) ≫ traceDual B j) := by
        rw [hone]; simp only [Category.id_comp]
      _ = ∑ y, qdim k (J₀ y) • ∑ i, ∑ j, splitCrossing (B j)
          (mapMerge F (traceDual (d y x) i) ≫ mapSplit F (d y x i) ≫ traceDual B j) := by
        simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
        have hl : ∀ (g : (F.obj (J₀ x) ⊗ A ⟶ J c)) j, splitCrossing (B j) g =
            splitCrossingLinear (k := k) A (F.obj (J₀ x)) (J c) (B j) g := fun _ _ => rfl
        simp only [hl, map_sum, map_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.smul_sum, Finset.sum_comm]
      _ = _ := by
        refine Finset.sum_congr rfl fun y _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        refine (sum_apply_traceDual_comp
          ((splitCrossingLinear (k := k) A (F.obj (J₀ x)) (J c)).compl₂
            (Linear.leftComp k (J c) (mapMerge F (traceDual (d y x) i))))
          (e y) B (mapSplit F (d y x i))).trans ?_
        exact Finset.sum_congr rfl fun l _ => splitCrossing_comp _ _ _ _
  have h₃ : ∀ y, ∑ x, qdim k (J₀ x) • ∑ i,
      splitCrossing (mapSplit F (d y x i)) (mapMerge F (traceDual (d y x) i)) =
      F.obj (J₀ y) ◁ (twist A).inv := fun y =>
    sum_qdim_smul_splitCrossing_map F hF hJ₀ a (J₀ y) fun x => d y x
  calc
    _ = qdim k (J c) • ∑ y, qdim k (J₀ y) • ∑ l, e y l ▷ A ≫
        (∑ x, qdim k (J₀ x) • ∑ i, splitCrossing (mapSplit F (d y x i))
          (mapMerge F (traceDual (d y x) i))) ≫ traceDual (e y) l ▷ A := by
      rw [h₁]
      refine congrArg _ ?_
      simp only [h₂, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
        Linear.comp_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = _ := by
      have key : ∀ y l, e y l ▷ A ≫ F.obj (J₀ y) ◁ (twist A).inv ≫ traceDual (e y) l ▷ A =
          (qdim k (J c))⁻¹ • J c ◁ (twist A).inv := by
        intro y l
        rw [whisker_exchange, ← comp_whiskerRight_assoc, basis_comp_traceDual, if_pos rfl]
        simp
      simp only [h₃, key]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul k, smul_smul, imageWeight, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      field_simp [qdim_ne_zero_of_hasScalarEnd (k := k) (J c)]

end Image

end HandleCalculus
