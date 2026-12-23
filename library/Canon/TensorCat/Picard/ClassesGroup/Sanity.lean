/-
Tests for the group law on Picard classes.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ClassesComparison
import Canon.TensorCat.Picard.AutoequivalenceGroup.Sanity
import Canon.TensorCat.Picard.BrauerPicardGroup.Sanity
import Canon.TensorCat.Picard.ClassesGroup
import Canon.TensorCat.Picard.Sanity

/-!
# Tests for the Picard group

Let `C` be a semisimple braided category over any field.

* Every two classes have a product, whose class is their product; the class of `C` is the
  identity and a one-sided inverse module category gives the inverse class.
* No other group law has this property.
* The induced bimodule categories make it a subgroup of the Brauer–Picard group.
* For fusion `C` it is the group of classes of objects in the Picard categorical group, and for
  non-degenerate fusion `C` that of the braided autoequivalences.
* For the vector spaces graded by a finite commutative group, with a non-degenerate braiding, it is
  the group of automorphisms that preserve the quadratic form: two for the toric code, six for the
  three-fermion theory. For `(ℤ/3)²` it is not commutative.
-/

noncomputable section

namespace TensorCat.PicardClassesGroupSanity

open CategoryTheory MonoidalCategory SemisimpleModuleCat FurtherTheory.PicardClosure
open PicardClasses (mk)

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

section Semisimple

variable [IsSemisimple C.carrier]

attribute [local instance] PicardClasses.group

/-- The class of a product of module categories is the product of the classes. -/
theorem mul_eq (M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible })
    (c : Product M.1 N.1 Q.1) : mk M * mk N = mk Q :=
  FurtherTheory.mk_mul_mk c

/-- Any two invertible module categories have an invertible product. -/
theorem exists_product (M N : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    ∃ Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
      Nonempty (Product M.1 N.1 Q.1) ∧ mk M * mk N = mk Q := by
  obtain ⟨P, ⟨c⟩⟩ := exists_product_of_isInvertible M.1 N.2
  exact ⟨⟨P, isInvertible_product_of_fusion c M.2 N.2⟩, ⟨c⟩, mul_eq _ _ _ c⟩

/-- The identity of the group is the class of `C`. -/
theorem one_eq : (1 : PicardClasses k C) = PicardSanity.unitClass C :=
  (mul_eq_left.1 (mul_eq ⟨_, isInvertible_self⟩ ⟨_, isInvertible_self⟩ ⟨_, isInvertible_self⟩
    ⟨selfComposite (self C), isModuleComposite_selfComposite (self C)⟩)).symm

/-- A module category whose product with `M` is `C` has the inverse class. -/
theorem inv_eq (M N : { M : SemisimpleModuleCat k C // M.IsInvertible })
    (c : Product M.1 N.1 (self C)) : (mk M)⁻¹ = mk N :=
  inv_eq_of_mul_eq_one_right ((mul_eq M N ⟨_, isInvertible_self⟩ c).trans one_eq.symm)

/-- A group law on the classes that sends the factors to the class of every product is this
one. -/
theorem group_unique (G : Group (PicardClasses k C))
    (hG : ∀ M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
      Nonempty (Product M.1 N.1 Q.1) → mk Q = G.mul (mk M) (mk N))
    (x y : PicardClasses k C) : G.mul x y = PicardClasses.group.mul x y := by
  induction x using Quot.ind with | _ M => ?_
  induction y using Quot.ind with | _ N => ?_
  obtain ⟨Q, hc, h⟩ := PicardClassesGroupSanity.exists_product M N
  exact (hG M N Q hc).symm.trans h.symm

attribute [local instance] BrauerPicardClasses.group in
/-- It is a subgroup of the Brauer–Picard group: that of the induced bimodule categories. -/
theorem exists_injective_brauerPicard :
    ∃ φ : PicardClasses k C →* BrauerPicardClasses k C, Function.Injective φ ∧
      ∀ M : { M : SemisimpleModuleCat k C // M.IsInvertible },
        φ (mk M) = BrauerPicardClasses.mk ⟨M.1.toBimod, isInvertible_toBimod_of_fusion M.2⟩ := by
  let ψ (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) : BrauerPicardClasses k C :=
    BrauerPicardClasses.mk ⟨M.1.toBimod, isInvertible_toBimod_of_fusion M.2⟩
  have hψ (M N) : ψ M = ψ N ↔ M.1.IsEquivalent N.1 :=
    (BrauerPicardGroupSanity.mk_eq_mk_iff _ _).trans
      ⟨isEquivalent_of_toBimod, fun ⟨F, h⟩ => ⟨F, h.2⟩⟩
  refine ⟨MonoidHom.mk' (Quot.lift ψ fun M N h => (hψ M N).2 h) fun x y => ?_, fun x y h => ?_,
    fun M => rfl⟩
  all_goals
    induction x using Quot.ind with | _ M => ?_
    induction y using Quot.ind with | _ N => ?_
  · obtain ⟨Q, ⟨c⟩, h⟩ := PicardClassesGroupSanity.exists_product M N
    exact (congrArg _ h).trans (BrauerPicardGroupSanity.mk_mul_mk c.1).symm
  · exact Quot.sound ((hψ M N).1 h)

end Semisimple

attribute [local instance] PicardClasses.group in
/-- For fusion `C` it is the group of classes of objects in the Picard categorical group. -/
theorem exists_mulEquiv_picardGroup [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] :
    ∃ φ : PicardClasses k C ≃* FurtherTheory.PicardGroup k C,
      ∀ M : { M : SemisimpleModuleCat k C // M.IsInvertible }, φ (mk M) =
        toSkeleton ⟨M.1, M.2⟩ :=
  FurtherTheory.exists_mulEquiv_picardGroup

attribute [local instance] PicardClasses.group in
/-- For non-degenerate `C` it is the group of braided autoequivalences of `C`. -/
theorem nonempty_mulEquiv_braidedAut [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) :
    Nonempty (PicardClasses k C ≃* Skeleton (BraidedAutGroupoid k C.carrier)) := by
  refine ⟨MulEquiv.mk (picardClassesEquiv hC) fun x y => ?_⟩
  induction x using Quot.ind with | _ M => ?_
  induction y using Quot.ind with | _ N => ?_
  obtain ⟨Q, ⟨c⟩, h⟩ := PicardClassesGroupSanity.exists_product M N
  exact (congrArg _ h).trans (picardClassesEquiv_product hC c)

section Pointed

open groupCohomology FurtherTheory

variable {A : Type} [CommGroup A] [Finite A] (ζ : mulAbelianCocycles₃ A ℂˣ)

/-- The vector spaces graded by a finite commutative group, for an abelian cocycle. -/
abbrev pointed : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (mulAbelianCocycles₃.toCocycle ζ)

/-- The braiding of the cocycle. -/
@[implicit_reducible]
def pointedBraided : BraidedCategory (pointed ζ).carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)))

theorem isFusion_pointed : IsFusion ℂ (pointed ζ).carrier :=
  VecG.isFusion

attribute [local instance] pointedBraided isFusion_pointed PicardClasses.group

variable {ζ}

/-- If the braiding is non-degenerate, the Picard group is that of the braided autoequivalences. -/
theorem nonempty_mulEquiv_pointed (hζ : ∀ g, (∀ a, ζ.1.2 g a * ζ.1.2 a g = 1) → g = 1) :
    Nonempty (PicardClasses ℂ (pointed ζ) ≃*
      BraidedAutGroup ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))) :=
  have h : HasTrivialMugerCenter (pointed ζ).carrier := VecG.hasTrivialMugerCenter hζ
  nonempty_mulEquiv_braidedAut h

/-- **Real example.**  If the braiding `c` of the spaces graded by `A` is non-degenerate, their
Picard group is that of the automorphisms of `A` that preserve the quadratic form `c(a, a)`. -/
theorem exists_hom_mulAut (hζ : ∀ g, (∀ a, ζ.1.2 g a * ζ.1.2 a g = 1) → g = 1) :
    ∃ φ : PicardClasses ℂ (pointed ζ) →* MulAut A, Function.Injective φ ∧
      ∀ σ, σ ∈ φ.range ↔ ∀ a, ζ.1.2 (σ a) (σ a) = ζ.1.2 a a := by
  obtain ⟨ψ⟩ := nonempty_mulEquiv_pointed hζ
  obtain ⟨φ, hφ, hr, -⟩ :=
    exists_injective_hom_mulAut (VecG.isGroupOfSimples_single ℂ _) (VecG.braiding_single_self ζ)
  refine ⟨φ.comp ψ.toMonoidHom, hφ.comp ψ.injective, fun σ => Iff.trans ?_ (hr σ)⟩
  exact ⟨fun ⟨x, hx⟩ => ⟨ψ x, hx⟩, fun ⟨x, hx⟩ => ⟨ψ.symm x,
    (congrArg φ (ψ.apply_symm_apply x)).trans hx⟩⟩

/-- **Real example.**  The Picard group of the toric code has two elements. -/
theorem natCard_toricCode : Nat.card (PicardClasses ℂ (pointed (VecG.toricCocycle ℂ))) = 2 := by
  obtain ⟨ψ⟩ := nonempty_mulEquiv_pointed (VecG.toricCocycle_nondegenerate (k := ℂ) two_ne_zero)
  exact (Nat.card_congr ψ.toEquiv).trans AutoequivalenceGroupSanity.natCard_toricCode

/-- That of the three-fermion theory has six. -/
theorem natCard_threeFermion :
    Nat.card (PicardClasses ℂ (pointed (VecG.threeFermionCocycle ℂ))) = 6 := by
  obtain ⟨ψ⟩ :=
    nonempty_mulEquiv_pointed (VecG.threeFermionCocycle_nondegenerate (k := ℂ) two_ne_zero)
  exact (Nat.card_congr ψ.toEquiv).trans AutoequivalenceGroupSanity.natCard_threeFermion

/-- That of the spaces graded by `(ℤ/3)²` is not commutative. -/
theorem exists_mul_ne_mul :
    ∃ x y : PicardClasses ℂ (pointed FourthInvariant.PlaneLines.cocycle), x * y ≠ y * x := by
  obtain ⟨ψ⟩ := nonempty_mulEquiv_pointed FourthInvariant.PlaneLines.cocycle_nondegenerate
  obtain ⟨x, y, h⟩ := AutoequivalenceGroupSanity.exists_mul_ne_mul
  exact ⟨ψ.symm x, ψ.symm y, fun e => h (ψ.symm.injective
    ((map_mul ψ.symm x y).trans (e.trans (map_mul ψ.symm y x).symm)))⟩

end Pointed

end TensorCat.PicardClassesGroupSanity

end
