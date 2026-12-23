/-
Tests for the classifying space of the Brauer–Picard 3-groupoid at a fusion category.
-/
import Canon.Lemmas.FurtherTheory.BrauerPicardSpace.CentreLines
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.TensorCat.Picard.BrauerPicard.Sanity
import Canon.TensorCat.Picard.ClassifyingSpace
import Canon.TensorCat.TC.Vect.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for `BBrPic(C)`

* A simplicial set with an edge other than the degenerate one at a vertex realises to more than
  the point at that vertex.
* So `BBrPic(Vec)` over `ℚ` is not a point.
* For every presentation of the Brauer–Picard categorical group the space is path connected and
  its fundamental group is the group of classes of objects.
* Over a fusion category a presentation exists, so the fundamental group is that of a categorical
  group `BrPic(C)` and the second homotopy group is the group of invertible objects of `Z(C)`.
* The fundamental group is the group of equivalence classes of invertible bimodule categories
  under the product over `C`; for the lines over `ℤ/3` it is not trivial.
* The third homotopy group is `k^×`; for vector spaces over `ℂ` it is not trivial.
* The homotopy groups above degree three are trivial.
* Values: over vector spaces the second homotopy group is trivial; for the lines over `A = ℤ/3`
  it is `A ⊕ A*`, of order nine.
* A simplicial map out of the nerve sends the base point to the point at the image of the unit
  vertex.
-/

noncomputable section

universe u w

open CategoryTheory

open scoped Simplicial

namespace TensorCat.ClassifyingSpaceSanity

/-- An edge that is not degenerate at `v` gives a point other than the one at `v`. -/
theorem exists_ne_realizationPoint {X : SSet.{u}} (v : X _⦋0⦌) (e : X _⦋1⦌)
    (he : e ≠ X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :
    ∃ p : SSet.toTop.obj X, p ≠ SSet.realizationPoint v := by
  classical
  -- the points all of whose carrying edges are degenerate at `v`
  let T : TopCat.{u} := TopCat.trivial.obj (ULift.{u} Bool)
  let P : ∀ n : ℕ, X _⦋n⦌ → stdSimplex ℝ (Fin (n + 1)) → Prop := fun n x t =>
    ∀ (i j : Fin (n + 1)) (h : i ≤ j), t i ≠ 0 → t j ≠ 0 →
      X.map (SimplexCategory.mkOfLe i j h).op x =
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  have supp : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (t : stdSimplex ℝ (Fin (n + 1))) (b : Fin (m + 1)),
      stdSimplex.map φ t b ≠ 0 ↔ ∃ a, φ a = b ∧ t a ≠ 0 := by
    intro n m φ t b
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact (not_congr (Finset.sum_eq_zero_iff_of_nonneg fun a _ => t.2.1 a)).trans (by simp; rfl)
  have nat : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (y : X _⦋m⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      P n (X.map φ.op y) t ↔ P m y (stdSimplex.map φ t) := by
    intro n m φ y t
    have edge : ∀ (i j : Fin (n + 1)) (h : i ≤ j),
        X.map (SimplexCategory.mkOfLe i j h).op (X.map φ.op y) =
          X.map (SimplexCategory.mkOfLe (φ i) (φ j) (φ.toOrderHom.monotone h)).op y := by
      intro i j h
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 4
      ext l
      fin_cases l <;> rfl
    constructor
    · intro H a b h ha hb
      obtain ⟨i, rfl, hi⟩ := (supp φ t a).1 ha
      obtain ⟨j, rfl, hj⟩ := (supp φ t b).1 hb
      rcases le_total i j with hij | hji
      · exact (edge i j hij).symm.trans (H i j hij hi hj)
      · have hφ : φ i = φ j := le_antisymm h (φ.toOrderHom.monotone hji)
        have hi' := (edge i i le_rfl).symm.trans (H i i le_rfl hi hi)
        revert h hb
        rw [← hφ]
        exact fun _ _ => hi'
    · intro H i j h hi hj
      exact (edge i j h).trans (H _ _ _ ((supp φ t _).2 ⟨i, rfl, hi⟩) ((supp φ t _).2 ⟨j, rfl, hj⟩))
  let val : ∀ n : SimplexCategoryᵒᵖ, X.obj n → C(stdSimplex ℝ (Fin (n.unop.len + 1)), T) :=
    fun n x => ⟨fun t => ULift.up (decide (P n.unop.len x t)), continuous_top⟩
  let f : X ⟶ TopCat.toSSet.obj T :=
    { app := fun n => ↾fun x => (T.toSSetObjEquiv n).symm (val n x)
      naturality := fun n m φ => by
        ext x
        apply (T.toSSetObjEquiv m).injective
        refine ((T.toSSetObjEquiv m).apply_symm_apply _).trans ?_
        ext t
        exact congrArg ULift.up (decide_eq_decide.2 (nat φ.unop x t)) }
  let F := (sSetTopAdj.homEquiv X T).symm f
  have key : ∀ (n : SimplexCategory) (a : X.obj (Opposite.op n))
      (t : stdSimplex ℝ (Fin (n.len + 1))),
      F (SSet.toTop.map (SSet.yonedaEquiv.symm a)
        (SSet.toTopSimplex.inv.app n (ULift.up t))) = val (Opposite.op n) a t := by
    intro n a t
    have hf : f = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map F :=
      ((sSetTopAdj.homEquiv X T).apply_symm_apply f).symm.trans (sSetTopAdj.homEquiv_unit _ _ _)
    have h1 := congrArg (fun g : X ⟶ TopCat.toSSet.obj T =>
      (T.toSSetObjEquiv (Opposite.op n)) (g.app (Opposite.op n) a) t) hf
    simp only [f, TypeCat.ofHom_apply, Equiv.apply_symm_apply] at h1
    refine Eq.trans ?_ h1.symm
    change _ = (((sSetTopAdj.unit.app X).app (Opposite.op n) a).down ≫ F) (ULift.up t)
    rw [sSetTopAdj_unit_app_app_down]
    rfl
  let t₀ : stdSimplex ℝ (Fin 1) := default
  let t₁ : stdSimplex ℝ (Fin 2) :=
    ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨SSet.toTop.map (SSet.yonedaEquiv.symm e)
    (SSet.toTopSimplex.inv.app ⦋1⦌ (ULift.up t₁)), fun h => ?_⟩
  have hv : P 0 v t₀ := by
    intro i j hij _ _
    congr 2
    exact congrArg (fun g => X.map (Quiver.Hom.op g)) (Subsingleton.elim _ _)
  have h1 := key ⦋1⦌ e t₁
  rw [h] at h1
  have h0 := key ⦋0⦌ v t₀
  have : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).toEquiv.subsingleton
  have hd : (SSet.toTopSimplex.inv.app ⦋0⦌ (ULift.up t₀) : SSet.toTop.obj (Δ[0] : SSet.{u})) =
      (default : SSet.toTop.obj (Δ[0] : SSet.{u})) :=
    Subsingleton.elim (α := SSet.toTop.obj (Δ[0] : SSet.{u})) _ _
  erw [hd] at h0
  have := h0.symm.trans h1
  have he' : P 1 e t₁ := (decide_eq_decide.1 (congrArg ULift.down this)).1 hv
  refine he ((?_ : _ = _).trans (he' 0 1 (by decide) (one_div_ne_zero two_ne_zero)
    (one_div_ne_zero two_ne_zero)))
  have hid : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ := by
    ext l
    fin_cases l <;> rfl
  exact (congrArg (fun g => g e) ((congrArg (fun g => X.map (Quiver.Hom.op g)) hid).trans
    (X.map_id _))).symm

/-- The classifying space for vector spaces over `ℚ` is not a point. -/
theorem brauerPicardSpace_vect_not_subsingleton :
    ¬ Subsingleton (brauerPicardSpace (FinTensorCat.vect ℚ)).right := by
  intro hs
  apply BrauerPicardSanity.sSet_one_not_subsingleton
  have hd : ∀ e : (brauerPicardSSet (FinTensorCat.vect ℚ)) _⦋1⦌,
      e = (brauerPicardSSet (FinTensorCat.vect ℚ)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (brauerPicardVertex (FinTensorCat.vect ℚ)) := by
    intro e
    by_contra he
    obtain ⟨p, hp⟩ := exists_ne_realizationPoint _ e he
    exact hp (hs.elim _ _)
  exact ⟨fun a b => (hd a).trans (hd b).symm⟩

/-- The base point is natural: it goes to the point at the image of the unit vertex. -/
theorem map_pt {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) {Y : SSet.{w + 2}}
    (f : brauerPicardSSet C ⟶ Y) :
    (SSet.toTop.map f).hom (brauerPicardSpace C).pt =
      SSet.realizationPoint (f.app _ (brauerPicardVertex C)) := by
  have h : SSet.yonedaEquiv.symm (brauerPicardVertex C) ≫ f =
      SSet.yonedaEquiv.symm (f.app _ (brauerPicardVertex C)) :=
    SSet.yonedaEquiv.injective (by simp)
  simp only [SSet.realizationPoint, ← h, Functor.map_comp]
  rfl

/-- Given a presentation `P` of the Brauer–Picard categorical group, every two points are joined by
a path, and the loops at the base point up to homotopy are the classes of objects of `P`, with
`⊠_C` as concatenation. -/
theorem pathConnectedSpace_and_exists_pi_one_equiv {k : Type w} [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{w, w, w + 1} k) [Simple (MonoidalCategoryStruct.tensorUnit C.carrier)]
    {P : Type (w + 2)} [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
    (S : BrauerPicardPresentation k C P) :
    PathConnectedSpace (brauerPicardSpace C).right ∧
      ∃ φ : Skeleton P ≃ HomotopyGroup.Pi 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt,
        ∀ a b, φ (a * b) = φ a * φ b :=
  haveI : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  ⟨SSet.pathConnectedSpace_toTop (v := brauerPicardVertex C)
      fun x => BimodClass.exists_δ_eq S _ x,
    BimodClass.exists_pi_one_equiv (brauerPicardVertex C) S⟩

/-- Over a fusion category the Brauer–Picard categorical group exists, its classes of objects are
the fundamental group of the space, and the second homotopy group is the group of invertible
objects of the Drinfeld centre up to isomorphism. -/
theorem exists_pi_one_and_nonempty_pi_two {k : Type w} [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier) :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P),
      Nonempty (BrauerPicardPresentation k C P) ∧
      ∃ φ : Skeleton P ≃ HomotopyGroup.Pi 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt,
        ∀ a b, φ (a * b) = φ a * φ b) ∧
      Nonempty (HomotopyGroup.Pi 2 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
        (Skeleton (DrinfeldCenter C.carrier))ˣ) := by
  have : Simple (MonoidalCategoryStruct.tensorUnit C.carrier) := hC.simple_unit
  let S := brauerPicardPresentation C
  have : IsCategoricalGroup (EquivClassCat.invertible C).FullSubcategory := S.isCategoricalGroup
  have : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  obtain ⟨θ, -⟩ := S.exists_isCentreIdentification
  exact ⟨⟨(EquivClassCat.invertible C).FullSubcategory, inferInstance, inferInstance, ⟨S⟩,
      BimodClass.exists_pi_one_equiv (brauerPicardVertex C) S⟩,
    (BimodClass.nonempty_pi_two_mulEquiv (brauerPicardVertex C) S).map
      fun e => e.trans θ.symm⟩

/-- The fundamental group is `BrPic(C)`: the classes of invertible bimodule categories up to
equivalence, the class of `C` being the identity and the class of any presentation of a product
`M ⊠_C N` being the product of the classes. -/
theorem exists_pi_one_bimoduleClasses {k : Type w} [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier) :
    ∃ Φ : { M : FinBimodCat k C C // M.IsInvertible } →
        HomotopyGroup.Pi 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt,
      Function.Surjective Φ ∧ (∀ M N, Φ M = Φ N ↔ M.1.IsEquivalent N.1) ∧
      Φ ⟨FinBimodCat.regular C, FinBimodCat.isInvertible_regular C⟩ = 1 ∧
      ∀ M N X, Nonempty (FinBimodCat.Composite M.1 N.1 X.1) → Φ X = Φ M * Φ N := by
  have : Simple (MonoidalCategoryStruct.tensorUnit C.carrier) := hC.simple_unit
  let P := (EquivClassCat.invertible C).FullSubcategory
  let d : BrauerPicardPresentation k C P := brauerPicardPresentation C
  have : IsCategoricalGroup P := d.isCategoricalGroup
  obtain ⟨-, φ, hφ⟩ := pathConnectedSpace_and_exists_pi_one_equiv C d
  choose ob F hF using d.exists_obj
  -- equivalent named categories come from isomorphic objects, and conversely
  have key : ∀ a b : P, toSkeleton a = toSkeleton b ↔
      ((brauerPicardClass k C).toBimod (d.obj a)).IsEquivalent
        ((brauerPicardClass k C).toBimod (d.obj b)) := by
    intro a b
    constructor
    · intro h
      obtain ⟨e⟩ := _root_.Quotient.exact h
      exact ⟨d.map e.hom, (d.map_isEquiv e.hom).2⟩
    · rintro ⟨G, hG⟩
      obtain ⟨f, -⟩ := d.map_surjective G ⟨hG, hG⟩
      exact _root_.Quotient.sound ⟨asIso f⟩
  have eqv : ∀ {M N L : FinBimodCat k C C}, M.IsEquivalent N → N.IsEquivalent L →
      M.IsEquivalent L := fun {M N L} ⟨G, hG⟩ ⟨H, hH⟩ =>
    ⟨G ≫ H, @Functor.isEquivalence_trans _ _ _ _ _ _ G.toFunctor H.toFunctor hG hH⟩
  have symm : ∀ {M N : FinBimodCat k C C}, M.IsEquivalent N → N.IsEquivalent M := by
    rintro M N ⟨G, hG⟩
    obtain ⟨H, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence G hG
    exact ⟨H, Functor.IsEquivalence.mk' G.toFunctor
      (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)⟩
  have named : ∀ M, ((brauerPicardClass k C).toBimod (d.obj (ob M))).IsEquivalent M.1 :=
    fun M => ⟨F M, (hF M).2⟩
  let Φ := fun M => φ (toSkeleton (ob M))
  have hΦ : ∀ M N, Φ M = Φ N ↔ M.1.IsEquivalent N.1 := fun M N =>
    φ.injective.eq_iff.trans ((key _ _).trans
      ⟨fun h => eqv (eqv (symm (named M)) h) (named N),
        fun h => eqv (eqv (named M) h) (symm (named N))⟩)
  refine ⟨Φ, fun g => ?_, hΦ, ?_, fun M N X ⟨c⟩ => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, toSkeleton a = φ.symm g := _root_.Quotient.exists_rep _
    exact ⟨d.obj a, (congrArg φ ((key _ a).2 (named (d.obj a)))).trans
      (by rw [ha, φ.apply_symm_apply])⟩
  · obtain ⟨G, hG⟩ := d.exists_unit
    have h1 : toSkeleton (ob ⟨FinBimodCat.regular C, FinBimodCat.isInvertible_regular C⟩) =
        toSkeleton (MonoidalCategoryStruct.tensorUnit P) := (key _ _).2 (eqv (named _) (symm ⟨G, hG.2⟩))
    have h2 := hφ 1 1
    rw [one_mul, left_eq_mul] at h2
    exact (congrArg φ (h1.trans Skeleton.one_eq.symm)).trans h2
  · obtain ⟨H, -, hH⟩ := (d.tensor (ob M) (ob N)).exists_isInduced_isEquivalence c (F M) (F N)
      (hF M).1 (hF N).1
    rw [show Φ X = φ (toSkeleton (ob X)) from rfl,
      (key _ (MonoidalCategoryStruct.tensorObj (ob M) (ob N))).2 (eqv (named X) (symm ⟨H, hH⟩)), Skeleton.toSkeleton_tensorObj, hφ]

/-- For the lines over `ℤ/3` the fundamental group is not trivial: inversion of the group gives an
invertible bimodule category that is not equivalent to the regular one. -/
theorem pi_one_lines_nontrivial :
    Nontrivial (HomotopyGroup.Pi 1 (brauerPicardSpace InversionExample.lines).right
      (brauerPicardSpace InversionExample.lines).pt) := by
  obtain ⟨Φ, -, hΦ, -, -⟩ :=
    exists_pi_one_bimoduleClasses InversionExample.lines InversionExample.lines_isFusion
  obtain ⟨M, hM, hne⟩ := InversionExample.exists_isInvertible_not_isEquivalent_regular
  exact ⟨Φ ⟨M, hM⟩, Φ ⟨_, FinBimodCat.isInvertible_regular _⟩, fun h => hne ((hΦ _ _).1 h)⟩

/-- The third homotopy group is the group of units of the field. -/
theorem nonempty_pi_three {k : Type w} [Field k] [IsAlgClosed k] (C : FinTensorCat.{w, w, w + 1} k)
    [Simple (MonoidalCategoryStruct.tensorUnit C.carrier)] :
    Nonempty (HomotopyGroup.Pi 3 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃* kˣ) :=
  haveI : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  BimodClass.nonempty_pi_three_mulEquiv (brauerPicardVertex C)

/-- The homotopy groups of the classifying space above degree three are trivial. -/
theorem subsingleton_pi {k : Type w} [Field k] [IsAlgClosed k] (C : FinTensorCat.{w, w, w + 1} k)
    [Simple (MonoidalCategoryStruct.tensorUnit C.carrier)] (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (brauerPicardSpace C).right (brauerPicardSpace C).pt) :=
  haveI : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  BimodClass.subsingleton_pi_of_four_le (brauerPicardVertex C) hn

/-- For vector spaces over `ℂ` the third homotopy group is not trivial. -/
theorem pi_three_vect_nontrivial :
    Nontrivial (HomotopyGroup.Pi 3 (brauerPicardSpace (FinTensorCat.vect ℂ)).right
      (brauerPicardSpace (FinTensorCat.vect ℂ)).pt) := by
  have : IsFusion ℂ (FinTensorCat.vect ℂ).carrier := fgModuleCat_isFusion
  have : Simple (MonoidalCategoryStruct.tensorUnit (FinTensorCat.vect ℂ).carrier) :=
    this.simple_unit
  obtain ⟨e⟩ := nonempty_pi_three (FinTensorCat.vect ℂ)
  have hne : (1 : ℂˣ) ≠ -1 := fun h => absurd (congrArg (fun u : ℂˣ => (u : ℂ).re) h) (by norm_num)
  exact ⟨e.symm 1, e.symm (-1), fun h => hne (e.symm.injective h)⟩

/-- Over vector spaces the second homotopy group is trivial: `Z(Vec) = Vec` has one invertible
object up to isomorphism. -/
theorem subsingleton_pi_two_vect {k : Type w} [Field k] [IsAlgClosed k] :
    Subsingleton (HomotopyGroup.Pi 2 (brauerPicardSpace (FinTensorCat.vect k)).right
      (brauerPicardSpace (FinTensorCat.vect k)).pt) := by
  obtain ⟨e⟩ := (exists_pi_one_and_nonempty_pi_two (FinTensorCat.vect k) fgModuleCat_isFusion).2
  have := FurtherTheory.nonempty_centreVect_units k
  exact e.toEquiv.subsingleton

/-- For the lines over `A = ℤ/3` the second homotopy group is `A ⊕ A*`, the invertible objects of
`Z(Vec_A)`, with `A*` identified with `A` by the non-degenerate pairing. -/
theorem nonempty_pi_two_lines :
    Nonempty (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) ≃*
      HomotopyGroup.Pi 2 (brauerPicardSpace InversionExample.lines).right
        (brauerPicardSpace InversionExample.lines).pt) := by
  obtain ⟨e⟩ := (exists_pi_one_and_nonempty_pi_two InversionExample.lines
    InversionExample.lines_isFusion).2
  obtain ⟨f⟩ := FurtherTheory.nonempty_centreLines_units
  exact ⟨f.trans e.symm⟩

/-- For the lines over `ℤ/3` the second homotopy group has nine elements. -/
theorem natCard_pi_two_lines :
    Nat.card (HomotopyGroup.Pi 2 (brauerPicardSpace InversionExample.lines).right
      (brauerPicardSpace InversionExample.lines).pt) = 9 := by
  obtain ⟨e⟩ := nonempty_pi_two_lines
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end TensorCat.ClassifyingSpaceSanity

end
