/-
Tests for Habiro Hopf algebras.
-/
import Canon.BraidRep.Basic
import Canon.Hopf.Adjoint
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantHopf
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleHopf
import Canon.Lemmas.FurtherTheory.HabiroHopf.OfBP
import Canon.Lemmas.FurtherTheory.HabiroHopf.ToBP
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Action
import Canon.Lemmas.Hopf.BorelTwo
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.FurtherNotions.QuadraticGauss
import Canon.Lemmas.StatementNotions.HabiroHopf.Pairs
import Canon.RingTheory.HopfAlgebra.Transmutation
import Canon.StatementNotions.HabiroHopf

/-!
# Tests for Habiro Hopf algebras

The adjoint action is conjugation on a group and `x ⊗ y ↦ ∑ x₁ y S(x₂)` among modules, and on a
power it acts on all factors at once.  It is braided cocommutative for cocommutative Hopf algebras
in symmetric categories and for commutative ones among modules, and not for Sweedler's algebra.  The
pairs over a group are a Habiro Hopf algebra, and a group is none.  The functions on a finite
abelian group with a quadratic form are one exactly when the Gauss sum is a square root of the
order.  A Habiro Hopf algebra is determined by its Hopf algebra and its ribbon element, and it is a
factorizable, anomaly-free BP Hopf algebra.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj TensorProduct

namespace StatementNotions.HabiroHopfSanity

/-! ### The adjoint action -/

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C) [HopfObj X]

/-- The adjoint action of a Hopf algebra on itself is that of the other construction in the library.
-/
theorem adjointAction_eq : adjointAction X = HandleCalculus.FreeBP.adjointAct X := by
  simp [adjointAction, HandleCalculus.FreeBP.adjointAct, HandleCalculus.FreeBP.compAct,
    HandleCalculus.FreeBP.rightAct, tensorHom_def', MonObj.mul_assoc]

/-- **The adjoint action is an action of the Hopf algebra on itself**: it is unital and associative,
and it respects the unit and the product acted upon. -/
theorem adjointAction_action :
    η[X] ▷ X ≫ adjointAction X = (λ_ X).hom ∧
      μ[X] ▷ X ≫ adjointAction X = (α_ X X X).hom ≫ X ◁ adjointAction X ≫ adjointAction X ∧
      X ◁ η[X] ≫ adjointAction X = (ρ_ X).hom ≫ ε[X] ≫ η[X] ∧
      X ◁ μ[X] ≫ adjointAction X =
        Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X) ≫ μ[X] := by
  have h₁ := HandleCalculus.FreeBP.IsModule.adjoint (X := X)
  have h₃ := HandleCalculus.FreeBP.one_linear (X := X)
  have h₄ := HandleCalculus.FreeBP.mul_linear_adjoint_adjoint (X := X)
  rw [← adjointAction_eq] at h₁ h₃ h₄
  refine ⟨h₁.one_act, h₁.mul_act, ?_, ?_⟩
  · rw [show X ◁ η[X] ≫ adjointAction X = _ from h₃, HandleCalculus.FreeBP.trivialAct]
    rw [unitors_equal, rightUnitor_naturality, Category.assoc]
  · rw [show X ◁ μ[X] ≫ adjointAction X = _ from h₄, ← Category.assoc, ← Category.assoc]
    congr 1
    simp [HandleCalculus.FreeBP.tensorAct, HandleCalculus.FreeBP.compAct, ActionAlgebra.actLeft,
      ActionAlgebra.actRight, tensorHom_def', tensorμ]

/-- On the unit object the adjoint action is the trivial one. -/
theorem adjointAction_zero_eq :
    adjointAction X 0 = HandleCalculus.FreeBP.trivialAct X (𝟙_ C) := by
  simp [adjointAction, HandleCalculus.FreeBP.trivialAct, unitors_equal]

/-- The adjoint action on a power is the diagonal action on the first factor and the rest. -/
theorem adjointAction_add_two_eq (n : ℕ) : adjointAction X (n + 2) =
    HandleCalculus.FreeBP.tensorAct (adjointAction X) (adjointAction X (n + 1)) := by
  simp [adjointAction, HandleCalculus.FreeBP.tensorAct, HandleCalculus.FreeBP.compAct,
    ActionAlgebra.actLeft, ActionAlgebra.actRight, tensorHom_def', tensorμ]

/-- The adjoint action makes every power of a Hopf algebra a module over it. -/
theorem isModule_adjointAction : ∀ n, HandleCalculus.FreeBP.IsModule (adjointAction X n)
  | 0 => adjointAction_zero_eq X ▸ .trivial
  | 1 => adjointAction_eq X ▸ .adjoint
  | n + 2 => adjointAction_add_two_eq X n ▸
      (isModule_adjointAction 1).tensor (isModule_adjointAction (n + 1))

/-- **The adjoint actions on all powers are actions**: they are unital and associative. -/
theorem adjointAction_power (n : ℕ) :
    η[X] ▷ powerObj X n ≫ adjointAction X n = (λ_ (powerObj X n)).hom ∧
      μ[X] ▷ powerObj X n ≫ adjointAction X n =
        (α_ X X (powerObj X n)).hom ≫ X ◁ adjointAction X n ≫ adjointAction X n :=
  ⟨(isModule_adjointAction X n).one_act, (isModule_adjointAction X n).mul_act⟩

/-- **The unit, the product and the counit intertwine the adjoint actions on the powers.** -/
theorem adjointAction_natural :
    X ◁ η[X] ≫ adjointAction X 1 = adjointAction X 0 ≫ η[X] ∧
      X ◁ μ[X] ≫ adjointAction X 1 = adjointAction X 2 ≫ μ[X] ∧
      X ◁ ε[X] ≫ adjointAction X 0 = adjointAction X 1 ≫ ε[X] := by
  rw [adjointAction_add_two_eq, adjointAction_zero_eq, adjointAction_eq]
  exact ⟨HandleCalculus.FreeBP.one_linear, HandleCalculus.FreeBP.mul_linear_adjoint_adjoint,
    HandleCalculus.FreeBP.counit_linear⟩

omit [BraidedCategory C] [HopfObj X] in
/-- The powers are the tensor powers that end in the unit object. -/
theorem nonempty_powerObj_iso : ∀ n, Nonempty (powerObj X n ≅ BraidRep.tensorPow X n)
  | 0 => ⟨Iso.refl _⟩
  | 1 => ⟨(ρ_ X).symm⟩
  | n + 2 => (nonempty_powerObj_iso (n + 1)).map (whiskerLeftIso X)

end

/-- **On a group the adjoint action is conjugation.** -/
theorem adjointAction_group {G : Type} [Group G] (a b c : G) :
    letI := EquivariantRel.groupHopf G
    (adjointAction (EquivariantRel.conjugation G : EquivariantRel G)).rel (a, b) c ↔
      c = a * b * a⁻¹ := by
  simp [adjointAction, EquivariantRel.groupDiag, EquivariantRel.groupMul, EquivariantRel.groupInv]

/-- **On two copies of a group the adjoint action is conjugation of both elements.** -/
theorem adjointAction_group_two {G : Type} [Group G] (a b b' c c' : G) :
    letI := EquivariantRel.groupHopf G
    (adjointAction (EquivariantRel.conjugation G : EquivariantRel G) 2).rel (a, (b, b')) (c, c') ↔
      c = a * b * a⁻¹ ∧ c' = a * b' * a⁻¹ := by
  simp [adjointAction, tensorμ, EquivariantRel.groupDiag, EquivariantRel.groupMul,
    EquivariantRel.groupInv]

/-- **On the pairs over a group the adjoint action of** `(h, g)` **is conjugation by** `g` **on the
pairs of degree** `h`.  Here the braiding is not symmetric. -/
theorem adjointAction_pairs {G : Type} [Group G] (h g x y a b : G) :
    letI := CrossedSetRel.pairHopf (G := G)
    (adjointAction (CrossedSetRel.pairs G)).rel ((h, g), (x, y)) (a, b) ↔
      h = y * x * y⁻¹ * x⁻¹ ∧ a = g * x * g⁻¹ ∧ b = g * y * g⁻¹ :=
  pairAdjoint_rel _ _

/-- The exchange of the two middle factors among crossed sets with relations: the degree of the
second acts on the third. -/
theorem tensorμ_rel {G : Type} [Group G] (A B C D : CrossedSetRel G)
    (p : ((A ⊗ B) ⊗ (C ⊗ D)).carrier) (q : ((A ⊗ C) ⊗ (B ⊗ D)).carrier) :
    (tensorμ A B C D).rel p q ↔ q = ((p.1.1, B.deg p.1.2 • p.2.1), (p.1.2, p.2.2)) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := q
  simp [tensorμ]

/-- The adjoint action on the square: the algebra is split in two, and each half acts on one factor.
-/
theorem adjointAction_two {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
    [HopfObj X] : adjointAction X 2 =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X) :=
  rfl

/-- **On two pairs over a group the adjoint action of** `(h, g)` **is conjugation by** `g` **if the
degrees of the two pairs have the product** `h`. -/
theorem adjointAction_pairs_two {G : Type} [Group G] (h g x y z w a b c d : G) :
    letI := CrossedSetRel.pairHopf (G := G)
    (adjointAction (CrossedSetRel.pairs G) 2).rel ((h, g), ((x, y), (z, w))) ((a, b), (c, d)) ↔
      h = (y * x * y⁻¹ * x⁻¹) * (w * z * w⁻¹ * z⁻¹) ∧ a = g * x * g⁻¹ ∧ b = g * y * g⁻¹ ∧
        c = g * z * g⁻¹ ∧ d = g * w * g⁻¹ := by
  let := CrossedSetRel.pairHopf (G := G)
  have h₁ : ∀ p q, (adjointAction (CrossedSetRel.pairs G)).rel p q ↔ _ := adjointAction_rel
  rw [adjointAction_two]
  simp only [CrossedSetRel.comp_rel, CrossedSetRel.tensorHom_rel, CrossedSetRel.whiskerRight_rel,
    h₁, tensorμ_rel, CrossedSetRel.comul_eq, exists_eq_left]
  simp [CrossedSetRel.smul_pairs, CrossedSetRel.commutator]
  constructor
  · rintro ⟨⟨e, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨?_, by group, by group, rfl, rfl⟩
    have := congrArg (fun q => (g * (w * z * w⁻¹ * z⁻¹) * g⁻¹ * (w * z * w⁻¹ * z⁻¹)⁻¹)⁻¹ * q *
      (g * (w * z * w⁻¹ * z⁻¹) * g⁻¹ * (w * z * w⁻¹ * z⁻¹)⁻¹) * (w * z * w⁻¹ * z⁻¹)) e
    group at this
    exact this.trans (by group)
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;> group

/-- **Among modules the adjoint action is** `x ⊗ y ↦ ∑ x₁ y S(x₂)`. -/
theorem adjointAction_module {R H : Type u} [CommRing R] [Ring H] [HopfAlgebra R H] {x : H} (y : H)
    {J : Type*} {s : Finset J} {a b : J → H}
    (h : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    letI := moduleHopf R H
    (adjointAction (ModuleCat.of R H)).hom (x ⊗ₜ[R] y) =
      ∑ i ∈ s, a i * y * HopfAlgebra.antipode R (b i) := by
  let := moduleHopf R H
  let X : ModuleCat R := ModuleCat.of R H
  let F : (X ⊗ X) ⊗ X ⟶ X :=
    (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X]
  have hF : ∀ a b : H, F.hom ((a ⊗ₜ[R] b) ⊗ₜ[R] y) = a * y * HopfAlgebra.antipode R b :=
    fun a b => rfl
  change F.hom (Coalgebra.comul x ⊗ₜ[R] y) = _
  rw [h, TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => hF _ _

/-- **Among modules the adjoint action is** `Hopf.adjoint`. -/
theorem adjointAction_eq_adjoint {R H : Type u} [CommRing R] [Ring H] [HopfAlgebra R H] (x y : H) :
    letI := moduleHopf R H
    (adjointAction (ModuleCat.of R H)).hom (x ⊗ₜ[R] y) = Hopf.adjoint R x y := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := R) x)
  refine (adjointAction_module y hs).trans ?_
  simp [Hopf.adjoint, hs]

/-- Over a field it is also `HopfAlgebra.adjointAction`. -/
theorem adjointAction_eq_adjointAction {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (x y : H) :
    letI := moduleHopf k H
    (adjointAction (ModuleCat.of k H)).hom (x ⊗ₜ[k] y) =
      HopfAlgebra.adjointAction (k := k) x y := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) x)
  refine (adjointAction_module y hs).trans ?_
  simp [HopfAlgebra.adjointAction, HopfAlgebra.sandwich, hs]

/-- **Among modules the adjoint action on two factors is**
`x ⊗ (y ⊗ z) ↦ ∑ (x₁ ▷ y) ⊗ (x₂ ▷ z)`, where `▷` is the adjoint action on one factor. -/
theorem adjointAction_module_two {R H : Type u} [CommRing R] [Ring H] [HopfAlgebra R H] {x : H}
    (y z : H) {J : Type*} {s : Finset J} {a b : J → H}
    (h : Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    letI := moduleHopf R H
    (adjointAction (ModuleCat.of R H) 2).hom (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      ∑ i ∈ s, (adjointAction (ModuleCat.of R H)).hom (a i ⊗ₜ[R] y) ⊗ₜ[R]
        (adjointAction (ModuleCat.of R H)).hom (b i ⊗ₜ[R] z) := by
  let := moduleHopf R H
  let X : ModuleCat R := ModuleCat.of R H
  let F : (X ⊗ X) ⊗ (X ⊗ X) ⟶ X ⊗ X := tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X)
  have hF : ∀ a b : H, F.hom ((a ⊗ₜ[R] b) ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (adjointAction X).hom (a ⊗ₜ[R] y) ⊗ₜ[R] (adjointAction X).hom (b ⊗ₜ[R] z) := fun a b => rfl
  change F.hom (Coalgebra.comul x ⊗ₜ[R] (y ⊗ₜ[R] z)) = _
  rw [h, TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => hF _ _

/-! ### Braided cocommutativity -/

/-- **In a symmetric category a cocommutative Hopf algebra has a braided cocommutative adjoint
action.** -/
theorem isBraidedCocommutative_of_comul_braiding {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) [HopfObj X] (h : Δ[X] ≫ (β_ X X).hom = Δ[X]) :
    IsBraidedCocommutative X := by
  have e : X ◁ adjointAction X ≫ (β_ X X).inv = (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫
      (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAction X ▷ X := by
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding,
      BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc]
  rw [IsBraidedCocommutative, e, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h]

/-- **A braided cocommutative adjoint action is natural for the coproduct, the antipode and the
braiding too.** -/
theorem adjointAction_natural_of_isBraidedCocommutative {C : Type*} [Category C]
    [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X] (h : IsBraidedCocommutative X) :
    X ◁ Δ[X] ≫ adjointAction X 2 = adjointAction X 1 ≫ Δ[X] ∧
      X ◁ 𝒮[X] ≫ adjointAction X 1 = adjointAction X 1 ≫ 𝒮[X] ∧
      X ◁ (β_ X X).hom ≫ adjointAction X 2 = adjointAction X 2 ≫ (β_ X X).hom := by
  rw [IsBraidedCocommutative] at h
  rw [adjointAction_add_two_eq]
  rw [adjointAction_eq] at h ⊢
  exact ⟨comul_linear h, (comul_linear h).antipode, braiding_linear h .adjoint⟩

/-- **A braided cocommutative adjoint action intertwines the coproduct.** -/
theorem adjointAction_comul {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} [HopfObj X] (h : IsBraidedCocommutative X) :
    X ◁ Δ[X] ≫ Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (adjointAction X ⊗ₘ adjointAction X) =
      adjointAction X ≫ Δ[X] := by
  rw [IsBraidedCocommutative] at h
  rw [adjointAction_eq] at h ⊢
  refine Eq.trans ?_ (comul_linear h)
  simp [HandleCalculus.FreeBP.tensorAct, HandleCalculus.FreeBP.compAct, ActionAlgebra.actLeft,
    ActionAlgebra.actRight, tensorHom_def', tensorμ]

/-- Cocommutative Hopf algebras over a commutative ring are examples. -/
theorem isBraidedCocommutative_module (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H]
    [Coalgebra.IsCocomm R H] :
    letI := moduleHopf R H
    IsBraidedCocommutative (ModuleCat.of R H) :=
  letI := moduleHopf R H
  isBraidedCocommutative_of_comul_braiding _
    (ModuleCat.hom_ext (LinearMap.ext (Coalgebra.comm_comul R)))

/-- **Among modules braided cocommutativity says** `∑ (x₁ ▷ y) ⊗ x₂ = ∑ (x₂ ▷ y) ⊗ x₁`, where `▷` is
the adjoint action. -/
theorem isBraidedCocommutative_module_iff (R H : Type u) [CommRing R] [Ring H] [HopfAlgebra R H] :
    letI := moduleHopf R H
    IsBraidedCocommutative (ModuleCat.of R H) ↔
      ∀ (x y : H) (J : Type u) (s : Finset J) (a b : J → H),
        Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i →
          ∑ i ∈ s, (adjointAction (ModuleCat.of R H)).hom (a i ⊗ₜ[R] y) ⊗ₜ[R] b i =
            ∑ i ∈ s, (adjointAction (ModuleCat.of R H)).hom (b i ⊗ₜ[R] y) ⊗ₜ[R] a i := by
  let := moduleHopf R H
  let X : ModuleCat R := ModuleCat.of R H
  let F : (X ⊗ X) ⊗ X ⟶ X ⊗ X :=
    (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAction X ▷ X
  let F' : (X ⊗ X) ⊗ X ⟶ X ⊗ X := (α_ X X X).hom ≫ X ◁ adjointAction X ≫ (β_ X X).inv
  have hF : ∀ (x y : H) (J : Type u) (s : Finset J) (a b : J → H),
      Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i →
        F.hom (Coalgebra.comul x ⊗ₜ[R] y) =
          ∑ i ∈ s, (adjointAction X).hom (a i ⊗ₜ[R] y) ⊗ₜ[R] b i := fun x y J s a b h => by
    rw [h, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hF' : ∀ (x y : H) (J : Type u) (s : Finset J) (a b : J → H),
      Coalgebra.comul (R := R) x = ∑ i ∈ s, a i ⊗ₜ[R] b i →
        F'.hom (Coalgebra.comul x ⊗ₜ[R] y) =
          ∑ i ∈ s, (adjointAction X).hom (b i ⊗ₜ[R] y) ⊗ₜ[R] a i := fun x y J s a b h => by
    rw [h, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  constructor
  · intro h x y J s a b hx
    exact (hF x y J s a b hx).symm.trans
      ((congrArg (fun q => q.hom (x ⊗ₜ[R] y)) h).trans (hF' x y J s a b hx))
  · intro h
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := R) x)
    exact (hF x y _ s _ _ hs).trans ((h x y _ s _ _ hs).trans (hF' x y _ s _ _ hs).symm)

/-- **A commutative Hopf algebra acts on itself through the counit**, and this action is braided
cocommutative whatever the coproduct is. -/
theorem isBraidedCocommutative_of_comm (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] :
    letI := moduleHopf R H
    (∀ x y : H, (adjointAction (ModuleCat.of R H)).hom (x ⊗ₜ[R] y) =
      Coalgebra.counit (R := R) x • y) ∧ IsBraidedCocommutative (ModuleCat.of R H) := by
  let := moduleHopf R H
  have had : ∀ x y : H, (adjointAction (ModuleCat.of R H)).hom (x ⊗ₜ[R] y) =
      Coalgebra.counit (R := R) x • y := fun x y => by
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := R) x)
    refine (adjointAction_module y hs).trans ?_
    have h := congrArg (LinearMap.mul' R H) (congrArg
      ((HopfAlgebra.antipode R (A := H)).lTensor H) hs)
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply] at h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h
    rw [Algebra.smul_def, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨had, (isBraidedCocommutative_module_iff R H).2 fun x y J s a b h => ?_⟩
  have h₁ := congrArg (TensorProduct.lid R H)
    (congrArg ((Coalgebra.counit (R := R) (A := H)).rTensor H) h)
  have h₂ := congrArg (TensorProduct.rid R H)
    (congrArg ((Coalgebra.counit (R := R) (A := H)).lTensor H) h)
  rw [Coalgebra.rTensor_counit_comul] at h₁
  rw [Coalgebra.lTensor_counit_comul] at h₂
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.rid_tmul, one_smul] at h₁ h₂
  calc _ = ∑ i ∈ s, y ⊗ₜ[R] (Coalgebra.counit (R := R) (a i) • b i) :=
        Finset.sum_congr rfl fun i _ => by rw [had, TensorProduct.smul_tmul]
    _ = ∑ i ∈ s, y ⊗ₜ[R] (Coalgebra.counit (R := R) (b i) • a i) := by
        rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum, ← h₁, ← h₂]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [had, TensorProduct.smul_tmul]

/-- **Braided cocommutativity is weaker than cocommutativity**: the functions on the group of upper
triangular matrices of size two have the first and not the second. -/
theorem isBraidedCocommutative_functions :
    letI := moduleHopf ℚ (BorelTwo.CoordRing ℚ)
    letI X := ModuleCat.of ℚ (BorelTwo.CoordRing ℚ)
    IsBraidedCocommutative X ∧ Δ[X] ≫ (β_ X X).hom ≠ Δ[X] := by
  refine ⟨(isBraidedCocommutative_of_comm _ _).2, fun h => ?_⟩
  let f : BorelTwo.CoordRing ℚ →ₐ[ℚ] ℚ := BorelTwo.lift ![1, 1, 1] (by simp)
  let g : BorelTwo.CoordRing ℚ →ₐ[ℚ] ℚ := BorelTwo.lift ![2, 0, 1] (by simp)
  have hf : ∀ i, f (BorelTwo.y i) = ![1, 1, 1] i := BorelTwo.lift_y _ _
  have hg : ∀ i, g (BorelTwo.y i) = ![2, 0, 1] i := BorelTwo.lift_y _ _
  have e : TensorProduct.comm ℚ _ _ (Coalgebra.comul (BorelTwo.y 1 : BorelTwo.CoordRing ℚ)) =
      Coalgebra.comul (R := ℚ) (BorelTwo.y 1) :=
    congrArg (fun q => q.hom (BorelTwo.y 1 : BorelTwo.CoordRing ℚ)) h
  have := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap) e
  simp [BorelTwo.comul_y, hf, hg] at this

/-- The coproduct `x ⊗ g + 1 ⊗ x` in Sweedler's algebra. -/
theorem comul_sweedler : Coalgebra.comul (R := ℚ) (Hopf.Sweedler.x : Hopf.Sweedler ℚ) =
    ∑ i : Fin 2, (![Hopf.Sweedler.x, 1] : Fin 2 → Hopf.Sweedler ℚ) i ⊗ₜ[ℚ]
      (![Hopf.Sweedler.g, Hopf.Sweedler.x] : Fin 2 → Hopf.Sweedler ℚ) i := by
  simp

/-- In Sweedler's algebra `x ▷ g = 2 x`. -/
theorem adjointAction_sweedler :
    letI := moduleHopf ℚ (Hopf.Sweedler ℚ)
    (adjointAction (ModuleCat.of ℚ (Hopf.Sweedler ℚ))).hom
      (Hopf.Sweedler.x ⊗ₜ[ℚ] Hopf.Sweedler.g) = (2 : ℚ) • (Hopf.Sweedler.x : Hopf.Sweedler ℚ) := by
  refine (adjointAction_module _ comul_sweedler).trans ?_
  simp
  exact (two_smul ℚ (Hopf.Sweedler.x : Hopf.Sweedler ℚ)).symm

/-- **Sweedler's algebra has no braided cocommutative adjoint action.** -/
theorem not_isBraidedCocommutative_sweedler :
    letI := moduleHopf ℚ (Hopf.Sweedler ℚ)
    ¬ IsBraidedCocommutative (ModuleCat.of ℚ (Hopf.Sweedler ℚ)) := by
  let := moduleHopf ℚ (Hopf.Sweedler ℚ)
  intro h
  have e := congrArg ((LinearMap.mul' ℚ ℚ).comp
      (TensorProduct.map Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffGLin))
    ((isBraidedCocommutative_module_iff ℚ (Hopf.Sweedler ℚ)).1 h Hopf.Sweedler.x
      Hopf.Sweedler.g _ _ _ _ comul_sweedler)
  rw [map_sum, map_sum] at e
  simp at e
  have e' := congrArg Hopf.Sweedler.coeffX adjointAction_sweedler
  simp at e'
  exact two_ne_zero (e'.symm.trans e)

/-! ### Habiro Hopf algebras -/

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- **A pairing inverse to a copairing is determined by it.** -/
theorem pairing_eq (A B : HabiroHopfObj X) (h : A.copairing = B.copairing) :
    A.pairing = B.pairing := by
  have h₁ := A.copairing_pairing
  have h₂ := B.pairing_copairing
  rw [h] at h₁
  calc A.pairing
    _ = ((ρ_ X).inv ≫ X ◁ B.copairing ≫ (α_ X X X).inv ≫ B.pairing ▷ X ≫ (λ_ X).hom) ▷ X ≫
        A.pairing := by rw [h₂, id_whiskerRight, Category.id_comp]
    _ = 𝟙 _ ⊗≫ X ◁ B.copairing ▷ X ⊗≫ (B.pairing ▷ (X ⊗ X) ≫ 𝟙_ C ◁ A.pairing) ⊗≫ 𝟙 _ := by
        monoidal
    _ = X ◁ ((λ_ X).inv ≫ B.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ A.pairing ≫ (ρ_ X).hom) ≫
        B.pairing := by
        rw [← whisker_exchange]
        monoidal
    _ = B.pairing := by rw [h₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [BraidedCategory C] in
/-- A central element of a monoid has at most one inverse. -/
theorem inverse_eq [MonObj X] {v w w' : 𝟙_ C ⟶ X}
    (hc : (λ_ X).inv ≫ v ▷ X ≫ μ[X] = (ρ_ X).inv ≫ X ◁ v ≫ μ[X])
    (h : (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w) ≫ μ[X] = η[X])
    (h' : (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w') ≫ μ[X] = η[X]) : w = w' := by
  have e : ∀ u : 𝟙_ C ⟶ X, (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ u) ≫ μ[X] = u ≫ (ρ_ X).inv ≫ X ◁ v ≫ μ[X] :=
    fun u => by
      rw [← hc, tensorHom_def']
      simp
  have k : ((ρ_ X).inv ≫ X ◁ v ≫ μ[X]) ≫ (ρ_ X).inv ≫ X ◁ w ≫ μ[X] = 𝟙 X := by
    calc _ = 𝟙 _ ⊗≫ X ◁ v ⊗≫ (μ[X] ▷ 𝟙_ C ≫ X ◁ w) ⊗≫ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ v ⊗≫ (X ⊗ X) ◁ w ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
          rw [← whisker_exchange]
          monoidal
      _ = (ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ w) ≫ μ[X]) ≫ μ[X] := by
          rw [MonObj.mul_assoc, MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 X := by rw [h, MonObj.mul_one, Iso.inv_hom_id]
  have := (e w).symm.trans (h.trans (h'.symm.trans (e w')))
  have := congrArg (· ≫ (ρ_ X).inv ≫ X ◁ w ≫ μ[X]) this
  simpa only [Category.assoc, k, Category.comp_id] using this

/-- **A Habiro Hopf algebra is determined by its Hopf algebra and its ribbon element.** -/
theorem eq_of_ribbon_eq (A B : HabiroHopfObj X) (h : A.hopf = B.hopf) (hr : A.ribbon = B.ribbon) :
    A = B := by
  have hp := pairing_eq A B
  obtain ⟨S, h₁, h₂, w, p, v, v', a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₇', a₈, a₉⟩ := A
  obtain ⟨T, k₁, k₂, z, q, u, u', b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₇', b₈, b₉⟩ := B
  subst h hr
  obtain rfl : v' = u' := inverse_eq a₁ a₂ b₂
  obtain rfl : w = z := a₅.trans b₅.symm
  obtain rfl : p = q := hp rfl
  obtain rfl : S = T := by
    rw [← Category.comp_id S, ← k₁, ← Category.assoc, h₂, Category.id_comp]
  rfl

/-- **A Habiro Hopf algebra is a factorizable, anomaly-free BP Hopf algebra**, whose ribbon morphism
is multiplication by the inverse of the ribbon element. -/
theorem exists_bpHopfObj (A : HabiroHopfObj X) :
    letI := A.hopf
    ∃ B : BPHopfObj X, B.IsFactorizable ∧ B.IsAnomalyFree ∧ B.hopf = A.hopf ∧
      B.copairing = A.copairing ∧ B.ribbon.hom = (λ_ X).inv ≫ A.ribbonInv ▷ X ≫ μ[X] :=
  ⟨A.toBP, A.isFactorizable_toBP, A.isAnomalyFree_toBP, rfl, rfl, rfl⟩

/-- **A factorizable, anomaly-free BP Hopf algebra is a Habiro Hopf algebra**, whose ribbon element
is the unit followed by the inverse ribbon morphism. -/
theorem exists_habiroHopfObj (B : BPHopfObj X) (hf : B.IsFactorizable) (hn : B.IsAnomalyFree) :
    letI := B.hopf
    ∃ A : HabiroHopfObj X, A.hopf = B.hopf ∧ A.copairing = B.copairing ∧
      A.ribbon = η[X] ≫ B.ribbon.inv ∧ A.ribbonInv = η[X] ≫ B.ribbon.hom :=
  ⟨.ofBP B hf hn, rfl, rfl, rfl, rfl⟩

end

/-- **The pairs of elements of the symmetric group on three letters are an example**, among
relations between crossed sets, where the braiding is not symmetric.  Its ribbon element consists of
the pairs `(h, h⁻¹)`. -/
theorem exists_pairs :
    ∃ A : HabiroHopfObj (CrossedSetRel.pairs (Equiv.Perm (Fin 3))),
      A.hopf = CrossedSetRel.pairHopf ∧
        ∀ h g : Equiv.Perm (Fin 3), A.ribbon.rel PUnit.unit (h, g) ↔ g = h⁻¹ :=
  ⟨pairHabiro _, rfl, fun h g => by simp [pairHabiro]⟩

/-- **A ribbon element is fixed by the antipode**: over a group the pairs `(h, h⁻¹ z)` are one only
if `z ^ 2 = 1`. -/
theorem sq_eq_one_of_ribbon {G : Type} [Group G] {z : G} (A : HabiroHopfObj (CrossedSetRel.pairs G))
    (hA : A.hopf = CrossedSetRel.pairHopf)
    (hr : ∀ h g : G, A.ribbon.rel PUnit.unit (h, g) ↔ g = h⁻¹ * z) : z ^ 2 = 1 := by
  have h := A.ribbon_antipode
  rw [hA] at h
  have e := congrArg (fun q => q.rel PUnit.unit ((1 : G), z)) h
  simp [hr, CrossedSetRel.antipode_eq, CrossedSetRel.commutator] at e
  obtain ⟨a, h₁, h₂⟩ := e
  obtain rfl : a = 1 := inv_eq_one.1 <| (conj_eq_one_iff (a := a⁻¹ * z)).1 <| by
    rw [h₁]; group
  rw [sq, mul_eq_one_iff_eq_inv]
  simpa using h₂

/-- **A group with more than one element is no Habiro Hopf algebra** among relations: its copairing
would be the pair of neutral elements, to which no pairing is inverse. -/
theorem not_habiro_group {G : Type} [Group G] [Nontrivial G] :
    ¬ ∃ A : HabiroHopfObj (EquivariantRel.conjugation G : EquivariantRel G),
      A.hopf = EquivariantRel.groupHopf G := by
  rintro ⟨A, hA⟩
  have h₂ := A.ribbon_ribbonInv
  have h₅ := A.copairing_eq
  have h₇ := A.copairing_pairing
  rw [h₅] at h₇
  rw [hA] at h₂ h₇
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have e₂ : ∀ b : G, _ := fun b => congrArg (fun q => q.rel PUnit.unit b) h₂
  have e₇ := congrArg (fun q => q.rel x x) h₇
  simp [EquivariantRel.groupMul, EquivariantRel.groupDiag, EquivariantRel.groupOne] at e₂ e₇
  obtain ⟨a, ha, b, c, ⟨hc, -⟩, rfl, -⟩ := e₇
  exact hx (mul_eq_one_comm.1 ((e₂ (a * c)).1 ⟨a, c, ⟨ha, hc⟩, rfl⟩))

section Functions

open FurtherTheory AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.FiniteGroupFunctions
open UnitQuadraticForm FurtherNotions.QuadraticGauss

variable {K : Type u} [Field K] {Γ : Type} [CommGroup Γ] [DecidableEq Γ] [Fintype Γ]

/-- **Among vector spaces the functions on a finite abelian group, with the inverse of a quadratic
form as ribbon element, are a Habiro Hopf algebra exactly when** the order of the group is not zero
in the field, the bicharacter is non-degenerate and the square of the Gauss sum is the order. -/
theorem exists_functions_iff (q : UnitQuadraticForm K Γ) :
    (∃ A : HabiroHopfObj (ModuleCat.of K (FiniteGroupFunctions K Γ)),
        A.hopf = moduleHopf K (FiniteGroupFunctions K Γ) ∧
          A.ribbon.hom (1 : K) = fun x => (((q.toFun x)⁻¹ : Kˣ) : K)) ↔
      (Fintype.card Γ : K) ≠ 0 ∧ (∀ y, (∀ x, q.bichar x y = 1) → y = 1) ∧
        (∑ x, (q.toFun x : K)) ^ 2 = Fintype.card Γ := by
  let F := FiniteGroupFunctions K Γ
  let X := ModuleCat.of K F
  constructor
  · rintro ⟨@⟨S, s, h₁, h₂, w, p, v, v', a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₇', a₈, a₉⟩, rfl, hv⟩
    have hv' : v'.hom (1 : K) = fun x => (q.toFun x : K) := by
      have e : v.hom (1 : K) * v'.hom (1 : K) = (1 : F) :=
        (congrArg (fun f : 𝟙_ (ModuleCat K) ⟶ X => f.hom (1 : K)) a₂).trans
          (_root_.map_one (algebraMap K F))
      funext x
      have := congrFun e x
      rw [hv] at this
      exact ((Units.inv_mul_eq_iff_eq_mul _).1 this).trans (mul_one _)
    have hw : w.hom (1 : K) = q.tensor := by
      refine ext₂ fun x y => ?_
      rw [ev₂_tensor, a₅]
      refine (ev₂_map_mul (v'.hom (1 : K)) x y (Coalgebra.comul (v.hom (1 : K)))).trans ?_
      rw [ev₂_comul, hv, hv', bichar, Units.val_mul, Units.val_mul]
    refine gauss_of_inverse q (fun x z => p.hom ((delta x : F) ⊗ₜ[K] (delta z : F)))
      (fun x z => ?_) ?_
    · let G : (X ⊗ X) ⊗ X ⟶ X := (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom
      have hG (a b f : F) : G.hom ((a ⊗ₜ[K] b) ⊗ₜ[K] f) = p.hom (b ⊗ₜ[K] f) • a := rfl
      have e : G.hom (w.hom (1 : K) ⊗ₜ[K] (delta z : F)) = delta z :=
        congrArg (fun g : X ⟶ X => g.hom (delta z : F)) a₇
      rw [hw, UnitQuadraticForm.tensor] at e
      simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum, hG] at e
      rw [← delta_apply z x]
      refine Eq.trans ?_ (congrArg (evalAt x) e)
      have hd (y : Γ) : evalAt x (delta y : F) = if x = y then 1 else 0 := delta_apply y x
      simp only [map_sum, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp [mul_comm]
    · have e : p.hom ((v.hom (1 : K) * v.hom (1 : K) : F) ⊗ₜ[K] (v.hom (1 : K) : F)) = (1 : K) :=
        congrArg (fun f : 𝟙_ (ModuleCat K) ⟶ 𝟙_ (ModuleCat K) => f.hom (1 : K)) a₈
      refine Eq.trans ?_ ((map_tmul_eq_sum p.hom _ _).symm.trans e)
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg (· * _) ?_
      change _ = v.hom (1 : K) x * v.hom (1 : K) x * v.hom (1 : K) z
      rw [hv]
  · rintro ⟨hn, h, hg⟩
    have hs : (∑ x, (q.toFun x : K)) ≠ 0 := fun h => hn (by rw [← hg, h]; simp)
    let c : Kˣ := (Units.mk0 _ hs)⁻¹
    have hc : (c : K) = (∑ x, (q.toFun x : K))⁻¹ := by simp [c]
    refine ⟨.ofBP (q.bpHopf c) ((q.contraction_eq_iff c).2 ⟨?_, h⟩)
      ((q.one_ribbon_integral_iff c).2 ?_), rfl, ?_⟩
    · rw [hc, ← hg]
      field_simp
    · rw [hc, inv_mul_cancel₀ hs]
    · change ((q.unit⁻¹ : (FiniteGroupFunctions K Γ)ˣ) : FiniteGroupFunctions K Γ) *
        algebraMap K (FiniteGroupFunctions K Γ) 1 = _
      rw [_root_.map_one, mul_one]
      rfl

/-- **The semion is no Habiro Hopf algebra**, though its bicharacter is non-degenerate: the square
of its Gauss sum is `2 i` and not `2`. -/
theorem not_habiro_semion :
    ¬ ∃ A : HabiroHopfObj (ModuleCat.of ℂ (FiniteGroupFunctions ℂ (Multiplicative (ZMod 2)))),
      A.hopf = moduleHopf ℂ (FiniteGroupFunctions ℂ (Multiplicative (ZMod 2))) ∧
        A.ribbon.hom (1 : ℂ) = fun x => (-Complex.I) ^ x.toAdd.val := by
  rintro ⟨A, h, h'⟩
  have e := ((exists_functions_iff semion).1 ⟨A, h, h'.trans (funext fun x => by
    simp [semion, ← inv_pow])⟩).2.2
  have e' : ∑ x, (semion.toFun x : ℂ) = 1 + Complex.I := by
    refine (Equiv.sum_comp Multiplicative.ofAdd fun x => (semion.toFun x : ℂ)).symm.trans ?_
    refine (Fin.sum_univ_two _).trans ?_
    change ((_ ^ 0 : ℂˣ) : ℂ) + ((_ ^ 1 : ℂˣ) : ℂ) = _
    simp
  rw [e'] at e
  have := congrArg Complex.im e
  simp [sq] at this

end Functions

end StatementNotions.HabiroHopfSanity

end
