/-
Tests for the centered structure on the relative tensor product of centered bimodule
categories.
-/
import Canon.PrTensor.CenteredComposite.Sanity
import Canon.PrTensor.CenteredRelativeTensor
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the centered structure on a relative tensor product

* The value is a centered bimodule category on the given bimodule category, it is presented
  as the composite of the two factors through the given presentation, and its centered
  structure at `m ⊠ n` is the composite of the left lineator, the centered structure of the
  first factor, the balancing, the centered structure of the second factor and the right
  lineator.
* It is the only centered bimodule category with this property, and it is the one built by
  the universal property.
* The regular centered bimodule is a unit on both sides; over the rational vector spaces, the
  vector spaces tensored with themselves over themselves, through the tensor product, are
  the vector spaces centered by the half-braidings.
* What fails: a twist of the regular centered bimodule by an automorphism of the central
  functor other than the identity is not the relative tensor product of the regular centered
  bimodule with itself, although it has the same bimodule category; for the representations
  of a commutative group the twist by an element other than the unit is not.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

namespace CenteredBimod

attribute [local instance] PrTensorLemmas.isMonoidal_centralAut

/-! ### The defining property -/

/-- The relative tensor product is a centered bimodule category on the given bimodule
category, presented as the composite of `M` and `N` through the given presentation. -/
theorem exists_composite_relativeTensor (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    ∃ c' : Composite M N (relativeTensor M N c),
      (relativeTensor M N c).toBimodCatB = P ∧ HEq c'.toComposite c := by
  rw [relativeTensor]
  generalize_proofs h
  obtain ⟨T, hP, hT, hc⟩ := h.choose_spec.1
  exact ⟨Composite.ofCenteringEq T hc, hP, hT⟩

/-- The underlying bimodule category of the relative tensor product is the given one. -/
theorem relativeTensor_toBimodCatB (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    (relativeTensor M N c).toBimodCatB = P :=
  (exists_composite_relativeTensor M N c).choose_spec.1

/-- The centered structure of the relative tensor product on the objects `m ⊠ n`: the left
lineator, `η^M_{p,m} ⊠ n`, the balancing, `m ⊠ η^N_{p,n}` and the right lineator, for a
presentation that lies over the given one. -/
theorem exists_relativeTensor_centering_eq (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    ∃ T : BimodCatB.Composite M.toBimodCatB N.toBimodCatB (relativeTensor M N c).toBimodCatB,
      HEq T c ∧ ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier),
        ((relativeTensor M N c).centering p ((T.functor.functor.obj m).obj n)).hom =
          μₗ (T.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
            (T.functor.functor.map (M.centering p m).hom).app n ≫
              (T.functor.balancing m (D.functor.obj p).1 n).hom ≫
                (T.functor.functor.obj m).map (N.centering p n).hom ≫
                  δᵣ (T.functor.functor.obj m) n (E.functor.obj p).1 := by
  obtain ⟨c', -, hc⟩ := exists_composite_relativeTensor M N c
  exact ⟨c'.toComposite, hc, c'.centering_eq⟩

/-! ### Uniqueness -/

/-- The relative tensor product is the only centered bimodule category on the given bimodule
category that the given presentation presents as the composite of `M` and `N`: the centered
structure is determined by its values on the objects `m ⊠ n`. -/
theorem eq_relativeTensor_iff (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) (Q : CenteredBimod C E) :
    Q = relativeTensor M N c ↔
      ∃ c' : Composite M N Q, Q.toBimodCatB = P ∧ HEq c'.toComposite c := by
  constructor
  · rintro rfl
    exact exists_composite_relativeTensor M N c
  · rintro ⟨c', hQ, hc⟩
    obtain ⟨c'', hQ', hc'⟩ := exists_composite_relativeTensor M N c
    exact Composite.eq_of_toComposite_heq c' c'' (hQ.trans hQ'.symm) (hc.trans hc'.symm)

/-- The relative tensor product is the centered bimodule category built on the given
bimodule category by the universal property of the presentation. -/
theorem relativeTensor_eq_ofBimodComposite (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) :
    relativeTensor M N c = ofBimodComposite M N c :=
  ((eq_relativeTensor_iff M N c _).2 ⟨Composite.ofBimodComposite M N c, rfl, HEq.rfl⟩).symm

/-- Every composite of centered bimodule categories is a relative tensor product with its
centered structure. -/
theorem Composite.eq_relativeTensor {M : CenteredBimod C D} {N : CenteredBimod D E}
    {Q : CenteredBimod C E} (c : Composite M N Q) : Q = relativeTensor M N c.toComposite :=
  (eq_relativeTensor_iff M N c.toComposite Q).2 ⟨c, rfl, HEq.rfl⟩

/-! ### Units and the vector spaces -/

/-- The left unit law: the relative tensor product of the regular centered bimodule of `C`
with `M`, through the left action, is `M`. -/
theorem relativeTensor_regular_left (M : CenteredBimod C D) :
    relativeTensor (regular C) M (BimodCatB.Composite.ofLeftAction M.toBimodCatB) = M :=
  ((eq_relativeTensor_iff (regular C) M _ M).2
    ⟨Composite.ofLeftAction M, rfl, HEq.rfl⟩).symm

/-- The right unit law: the relative tensor product of `M` with the regular centered bimodule
of `D`, through the right action, is `M`. -/
theorem relativeTensor_regular_right (M : CenteredBimod C D) :
    relativeTensor M (regular D) (BimodCatB.Composite.ofRightAction M.toBimodCatB) = M :=
  ((eq_relativeTensor_iff M (regular D) _ M).2
    ⟨Composite.ofRightAction M, rfl, HEq.rfl⟩).symm

/-- Over the rational numbers, the vector spaces tensored with themselves over themselves,
through the tensor product of vector spaces, are the vector spaces as the regular centered
bimodule: the centered structure is the half-braiding. -/
theorem relativeTensor_regular_vect_rat :
    relativeTensor (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))
        (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))
        (BimodCatB.Composite.ofLeftAction
          (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))).toBimodCatB) =
      regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)) :=
  relativeTensor_regular_left _

/-! ### Centered structures that are not the one of the relative tensor product -/

/-- The twist of the regular centered bimodule of `C` by an automorphism `θ` of the central
functor, a centered structure on the same bimodule category, is the relative tensor product
of the regular centered bimodule with itself exactly when `θ` is the identity. -/
theorem twist_eq_relativeTensor_regular_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    (regular C).twist θ =
        relativeTensor (regular C) (regular C)
          (BimodCatB.Composite.ofLeftAction (regular C).toBimodCatB) ↔
      θ = Iso.refl C.functor := by
  rw [relativeTensor_regular_left]
  exact twist_regular_eq_regular_iff C θ

/-- For the representations of a commutative group `G` and an element `g ≠ 1`, the twist of
the regular centered bimodule by the action of `g` is not the relative tensor product of the
regular centered bimodule with itself. -/
theorem twist_centralAut_ne_relativeTensor_regular (k : Type u) [Field k] (G : Type)
    [CommGroup G] (g : G) (hg : g ≠ 1) :
    (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
        (PrTensorLemmas.centralAut k g) ≠
      relativeTensor (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
        (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
        (BimodCatB.Composite.ofLeftAction
          (regular (PrTensorLemmas.regularCentralAlg
            (PrTensorLemmas.repBrTensCat k G))).toBimodCatB) := by
  rw [Ne, twist_eq_relativeTensor_regular_iff]
  intro h
  exact PrTensorLemmas.centralAut_hom_ne_id k hg (congrArg Iso.hom h)

end CenteredBimod

end PrTensor
