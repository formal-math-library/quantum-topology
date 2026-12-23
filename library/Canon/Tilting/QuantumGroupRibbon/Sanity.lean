import Canon.Tilting.QuantumGroupRibbon
import Canon.Tilting.QuantumGroupCategory.Sanity
import Canon.TensorCat.QuotientBraided
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.AffineA1
import Canon.Lemmas.RootSystem.TypeD4
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.Tilting.RankZero
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneBraided
import Canon.Lemmas.Tilting.RankOneBraidedNatural
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.TensorCat.Ribbon
import Canon.TensorCat.QuotientBraided.Sanity
import Canon.Lemmas.TensorCat.GaussSum
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.QuotientExactPairing
import Canon.Lemmas.TensorCat.QuotientRibbonTrace
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.Ribbon.QuantumGroup
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.Lemmas.RootSystem.AffineWeylSign
import Canon.Lemmas.Tilting.LowRank.IntegerWeightTransparent

/-!
# Tests for the ribbon structure of the category of a quantum group

* The structure induced by the modules: for a Cartan datum of finite type, a braiding and a
  twist of the tensor products of tilting modules that are given by the R-matrix on the
  underlying modules induce, on the quotient, the ribbon structure of the R-matrix.
* Uniqueness: two braidings and two automorphisms of the identity functor that are both the
  ribbon structure of the R-matrix are equal.
* Infinite type: the ribbon structure of the R-matrix exists in finite type only.  A Cartan datum
  that is not of finite type has no longest element in its Weyl group, and no braiding and no
  automorphism of the identity functor qualify; so it is for the affine datum of type `A₁⁽¹⁾`.
* The word: the condition along one reduced word of the longest element is the condition along
  every one of them.
* The root `s`: in type `D₄` all the integers `D (x, y)` are even, so only `s ^ 2` enters
  the factor `q^(x, y)`: it is the root of order `L = 2` of the source.
* Finite type, existence: for every Cartan datum of finite type, at every unit `s` of a field of
  characteristic zero, the category of the quantum group has the ribbon structure of the
  R-matrix; so the structure exists if and only if the datum is of finite type.  Whatever duals
  are chosen, it is a ribbon structure: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, and the
  component of `θ` at the dual of an object is the dual of its component at the object.
* Rank zero: for a Cartan datum on the empty index set the category of the quantum group has the
  ribbon structure of the R-matrix, the classes of the exchanges of the factors with the
  identity as twist, and no other twist qualifies.
* Quantum `sl₂` at `q = s ^ 2`, existence: at every unit `s` of a field of characteristic zero,
  roots of unity included, the category of the quantum group has the ribbon structure of the
  R-matrix.  On the tensor products of tilting modules the braidings and the twists of the
  R-matrix are isomorphisms of modules, natural, and the braidings satisfy the two hexagon
  identities.
* Quantum `sl₂` at `q = s ^ 2`, the ribbon laws: a braiding `c` and an automorphism `θ` that
  form the ribbon structure of the R-matrix satisfy `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`,
  and, for every choice of duals, the component of `θ` at the dual of an object is the dual of
  its component at the object: `θ` is a ribbon structure.
* Quantum `sl₂` at `q = s ^ 2`: the braiding `c` of the R-matrix of the class of the natural
  module with itself satisfies the Hecke relation `c ∘ c = (s - s⁻³) c + s⁻² 1`, with the
  eigenvalues `s` and `-s⁻³`, and `c ∘ c` is not the identity when `(s - s⁻³)² ≠ (1 - s⁻²)²` and
  `s ^ 2 + s ^ (-2) ≠ 0`, so the braiding is not a symmetry; the twist of the R-matrix at the
  class of the natural module, which is an object of the category at every `s`, is the scalar
  `s ^ 3 = q^(3/2)`; so the identity automorphism is
  not the twist of the R-matrix when `s ^ 3 ≠ 1` and the quantum dimension `s ^ 2 + s ^ (-2)` of
  the natural module is not zero, whatever the braiding.
* Duality: the duality of the modules passes to the classes.  When the dual of a tensor product
  of tilting modules is again one, the classes of its coevaluation and of its evaluation form a
  duality of the classes, and for every choice of duals of the category the dual of the class of
  a module is isomorphic to the class of its dual.  A ribbon structure of the R-matrix comes with
  the tilting modules being closed under tensor products and duals, and then, as for quantum
  `sl₂` at every parameter, the category has duals.  The class of the zero map is not the
  coevaluation of a duality of the unit object with itself.
* Quantum `sl₂` at `q = s ^ 2`, the quantum dimension formula: for a braiding and an
  automorphism `θ` that form the ribbon structure of the R-matrix and every choice of duals, the
  trace of the class of an endomorphism `f` is the trace of `K_{2ρ} ∘ f`, the quantum trace by
  which the negligible morphisms are defined; the dimension of the class of a module is the
  trace of `K_{2ρ}` on it, the quantum integer `[n + 1]` for the Weyl module of highest weight
  `n`, and the dimension of a tensor product of two objects is the product of their dimensions.
* A simple Lie algebra: the dimension of the class of the tilting module of a weight of the
  alcove is Weyl's quotient of products, which changes by the sign under the dot action of the
  affine Weyl group; for a simply laced algebra and `κ` prime to `D` the only transparent
  simple object with integer weights is the unit.
* Roots of unity: for a simple Lie algebra at `q = exp(πi/(dκ))` the category of the quantum
  group is fusion, it has the ribbon structure of the R-matrix and its simple objects have the
  twists `s ^ (D (x, x) + 2 D (x, ρ))` of weights `x` of the Weyl alcove; for quantum `sl₂` at
  `q = exp(πi/3)` the twist is not the identity and the braiding is not a symmetry.
-/

namespace Tilting

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace QuantumGroupRibbonSanity

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

section Link

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- For a Cartan datum of finite type, a braiding and a twist of the tensor products of tilting
modules that are given on the underlying modules by the R-matrix, along every reduced word of
the longest element of the Weyl group, induce on the category of the quantum group the ribbon
structure of the R-matrix: the braiding of the quotient by a tensor ideal and the induced
automorphism of its identity functor. -/
theorem isRMatrixRibbon_quotient (hC : C.IsFiniteType)
    [BraidedCategory (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory]
    (θ : 𝟭 (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory)
    (h : ∀ w : List I, C.IsLongestWord w →
      ∀ X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
        (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
          (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w) :
    @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s
      (TensorIdeal.Quotient.braidedCategory _) (TensorIdeal.Quotient.natIsoId _ θ) :=
  @quantumGroupCategory.isRMatrixRibbon_of_forall I _ _ C k _ _ s
    (TensorIdeal.Quotient.braidedCategory _) (TensorIdeal.Quotient.natIsoId _ θ) hC fun w hw X Y =>
    ⟨⟨(β_ X Y).hom, (h w hw X Y).1, rfl⟩, ⟨θ.hom.app X, (h w hw X Y).2, rfl⟩⟩

end Link

section Unique

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The ribbon structure of the R-matrix is unique: two braidings of the category of the quantum
group, each with an automorphism of the identity functor, that are both the ribbon structure of
the R-matrix are equal, and so are the two automorphisms. -/
theorem isRMatrixRibbon_unique
    (b₁ b₂ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
    (θ₁ θ₂ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index)))
    (h₁ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₁ θ₁)
    (h₂ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₂ θ₂) :
    b₁ = b₂ ∧ θ₁ = θ₂ := by
  obtain ⟨w, hw⟩ := (C.exists_isLongestWord_iff).2 (quantumGroupCategory.IsRMatrixRibbon.isFiniteType (b := b₁) h₁)
  refine ⟨BraidedCategory.eq_of_braiding_eq _ _ fun X Y => ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := (quantumGroupCategory.IsRMatrixRibbon.forall_isLongestWord (b := b₁) h₁ w hw X.as Y.as).1
    obtain ⟨b', hb', e'⟩ := (h₂.forall_isLongestWord w hw X.as Y.as).1
    have hbb : b = b' := by
      ext : 1
      apply Hopf.FDRep.hom_ext
      exact hb.trans hb'.symm
    apply Iso.ext
    exact e.trans ((congrArg _ hbb).trans e'.symm)
  · ext X
    obtain ⟨t, ht, e⟩ := (quantumGroupCategory.IsRMatrixRibbon.forall_isLongestWord (b := b₁) h₁ w hw X.as X.as).2
    obtain ⟨t', ht', e'⟩ := (h₂.forall_isLongestWord w hw X.as X.as).2
    have htt : t = t' := by
      ext : 1
      apply Hopf.FDRep.hom_ext
      exact ht.trans ht'.symm
    exact e.trans ((congrArg _ htt).trans e'.symm)

/-- Of two braidings that are the ribbon structure of the R-matrix, the isomorphisms
`X ⊗ Y ≅ Y ⊗ X` of the first are those of the second. -/
theorem braiding_app_eq_of_isRMatrixRibbon
    (b₁ b₂ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
    (θ₁ θ₂ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index)))
    (h₁ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₁ θ₁)
    (h₂ : @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b₂ θ₂)
    (X Y : quantumGroupCategory C (s ^ C.index)) :
    (b₁.braiding X Y).hom = (b₂.braiding X Y).hom := by
  rw [(isRMatrixRibbon_unique C s b₁ b₂ θ₁ θ₂ h₁ h₂).1]

/-- The ribbon structure of the R-matrix exists in finite type only: the Weyl group of a Cartan
datum that is not of finite type has no longest element, and no braiding of the category of the
quantum group and no automorphism of its identity functor qualify.  The simple Lie algebras of
the source are of finite type. -/
theorem not_isRMatrixRibbon_of_not_isFiniteType (hC : ¬ C.IsFiniteType)
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))) :
    ¬ quantumGroupCategory.IsRMatrixRibbon C s θ :=
  fun h => hC h.isFiniteType

/-- A braiding and an automorphism of the identity functor that form the ribbon structure of the
R-matrix come with a longest element of the Weyl group: some word in the simple reflections is a
reduced word of it. -/
theorem exists_isLongestWord_of_isRMatrixRibbon
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (h : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    ∃ w : List I, C.IsLongestWord w :=
  (C.exists_isLongestWord_iff).2 h.isFiniteType

end Unique

section Normalisation

/-- In type `D₄`, where the determinant `D` of the Cartan matrix is `4` and the least `L` with
`L (x, y)` integral for all weights is `2`, the integers `D (x, y)` are all even.  So
`q^(x, y) = s ^ (D (x, y))` is the power `(s ^ 2) ^ (D (x, y) / 2)` of a square root of `q`: the
structure at `s` is the one at the parameter `s ^ 2` of the source, whose `L`-th power is `q`. -/
theorem even_scaledWeightForm_typeD4 (x y : Fin 4 → ℤ) :
    Even (CartanDatum.typeD4.scaledWeightForm x y) := by
  have h : ∀ i j : Fin 4, (2 : ℤ) ∣
      (Matrix.diagonal (fun l => (CartanDatum.typeD4.d l : ℤ)) *
        CartanDatum.typeD4.cartan.adjugate) i j := by
    decide
  rw [CartanDatum.scaledWeightForm, even_iff_two_dvd]
  refine Finset.dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
  rw [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (h i j) _

end Normalisation

section Affine

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- For the affine Cartan datum of type `A₁⁽¹⁾`, whose Weyl group is infinite and has no
longest element, there is no ribbon structure of the R-matrix: no braiding and no automorphism
of the identity functor qualify. -/
theorem not_isRMatrixRibbon_affineA1
    [BraidedCategory (quantumGroupCategory CartanDatum.affineA1 (s ^ CartanDatum.affineA1.index))]
    (θ : 𝟭 (quantumGroupCategory CartanDatum.affineA1 (s ^ CartanDatum.affineA1.index)) ≅
      𝟭 (quantumGroupCategory CartanDatum.affineA1 (s ^ CartanDatum.affineA1.index))) :
    ¬ quantumGroupCategory.IsRMatrixRibbon CartanDatum.affineA1 s θ :=
  fun h => CartanDatum.not_exists_isLongestWord_affineA1
    ((CartanDatum.exists_isLongestWord_iff _).2 h.isFiniteType)

end Affine

section FiniteType

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- Every Cartan datum of finite type, at every unit `s` of a field of characteristic zero, roots
of unity included: the category of the quantum group has the ribbon structure of the R-matrix.
The tensor products of tilting modules are braided by the R-matrix along a reduced word of the
longest element, the braiding does not depend on the word, and the twist of the pivotal
structure of `K_{2ρ}` is the twist of the R-matrix; their classes are the braiding and the
twist. -/
theorem exists_isRMatrixRibbon_of_isFiniteType (hC : C.IsFiniteType) :
    ∃ (b : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b θ := by
  have : Fact C.IsFiniteType := ⟨hC⟩
  have hd : ∀ M, quantumGroupCategory.tilting C (s ^ C.index) M →
      quantumGroupCategory.tilting C (s ^ C.index) Mᘁ := by
    rw [quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C _ hC]
    exact fun _ h => isTilting_rightDual C (s ^ C.index) hC h
  have : Fact (∀ M, quantumGroupCategory.tilting C (s ^ C.index) M →
      quantumGroupCategory.tilting C (s ^ C.index) Mᘁ) := ⟨hd⟩
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hP : ∀ M, quantumGroupCategory.tilting C (s ^ C.index) M → RestrictedUq.IsTypeOne M.ρ :=
    fun _ h => quantumGroupCategory.isTypeOne_of_tilting _ _ h
  let _ := RestrictedUq.braidedCategoryOfIsLongestWord C s
    (quantumGroupCategory.tilting C (s ^ C.index)) hP hw₀
  exact ⟨TensorIdeal.Quotient.braidedCategory _,
    TensorIdeal.Quotient.natIsoId _ (TensorCat.pivotalTwist _ pivotalIso pivotalIso_naturality),
    isRMatrixRibbon_quotient C s hC (TensorCat.pivotalTwist _
      pivotalIso pivotalIso_naturality) fun w hw X Y =>
      ⟨RestrictedUq.braiding_eq_of_isLongestWord C s (hP _ X.property) (hP _ Y.property) hw₀ hw,
        RestrictedUq.pivotalTwist_hom_app_hom_val C s _ w
          (fun X => RestrictedUq.braiding_eq_of_isLongestWord C s (hP _ X.property)
            (hP _ X.property) hw₀ hw) X⟩⟩

/-- The ribbon structure of the R-matrix exists exactly for the Cartan data of finite type, the
data of the semisimple Lie algebras: at every unit `s` of a field of characteristic zero, some
braiding of the category of the quantum group and some automorphism of its identity functor form
the ribbon structure of the R-matrix if and only if the datum is of finite type. -/
theorem exists_isRMatrixRibbon_iff_isFiniteType :
    (∃ (b : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b θ) ↔ C.IsFiniteType :=
  ⟨fun ⟨_, _, h⟩ => h.isFiniteType, exists_isRMatrixRibbon_of_isFiniteType C s⟩

/-- Every Cartan datum, at every unit `s` of a field of characteristic zero: the ribbon structure
of the R-matrix is a ribbon structure, whatever duals are chosen.  A braiding `c` and an
automorphism `θ` of the identity functor that form the ribbon structure of the R-matrix satisfy
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, and the component of `θ` at the dual of an object
is the dual of its component at the object. -/
theorem isRibbon_of_isRMatrixRibbon [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [r : RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    TensorCat.IsRibbon θ := by
  obtain ⟨r', h⟩ := hθ.exists_isRibbon
  exact (TensorCat.isRibbon_iff_of_rightRigid r' r θ).1 h

/-- The choice of the word is harmless: the condition, which names one reduced word of the
longest element, says that the datum is of finite type and that along every such word the
braiding of the classes of two objects is the class of a homomorphism that acts as the R-matrix
followed by the exchange of the factors and the component of `θ` the class of one that acts as
the inverse of the ribbon element. -/
theorem isRMatrixRibbon_iff_forall_isLongestWord
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))) :
    quantumGroupCategory.IsRMatrixRibbon C s θ ↔ C.IsFiniteType ∧
      ∀ w : List I, C.IsLongestWord w →
        ∀ X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
          (∃ c : X ⊗ Y ⟶ Y ⊗ X, c.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
            (β_ ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
              ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)).hom =
                (quantumGroupCategory.functor C (s ^ C.index)).map c) ∧
          ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
            θ.hom.app ((quantumGroupCategory.functor C (s ^ C.index)).obj X) =
              (quantumGroupCategory.functor C (s ^ C.index)).map t :=
  ⟨fun h => ⟨h.isFiniteType, h.forall_isLongestWord⟩,
    fun h => quantumGroupCategory.isRMatrixRibbon_of_forall C s h.1 h.2⟩

/-- The category of the quantum group of finite type is that of the tilting modules modulo
negligible morphisms: a ribbon structure of the R-matrix comes with the tilting modules being
closed under tensor products and duals. -/
theorem tiltingClosed_of_isRMatrixRibbon [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    (isTilting C (s ^ C.index)).IsMonoidal ∧
      ∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ :=
  ⟨isMonoidal_isTilting_of_isFiniteType C (s ^ C.index) hθ.isFiniteType,
    fun _ h => isTilting_rightDual C (s ^ C.index) hθ.isFiniteType h⟩

end FiniteType

section RankZero

variable {I : Type v} [Fintype I] [DecidableEq I] [IsEmpty I] (C : CartanDatum I) {k : Type u}
  [Field k] [Algebra ℚ k] (s : kˣ)

/-- The quantum group of rank zero: for a Cartan datum on the empty index set, whose restricted
quantum group consists of the scalars, the category of the quantum group has the ribbon
structure of the R-matrix.  Its braiding isomorphisms are the classes of the exchanges of the
factors, and its twist is the identity. -/
theorem exists_isRMatrixRibbon_of_isEmpty :
    ∃ b : BraidedCategory (quantumGroupCategory C (s ^ C.index)),
      (∀ X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
        ∃ c : X ⊗ Y ⟶ Y ⊗ X,
          c.hom.1 = (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap ∧
            (@BraidedCategory.braiding _ _ _ b
              ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
              ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)).hom =
                (quantumGroupCategory.functor C (s ^ C.index)).map c) ∧
      @quantumGroupCategory.IsRMatrixRibbon I _ _ C k _ _ s b
        (Iso.refl (𝟭 (quantumGroupCategory C (s ^ C.index)))) := by
  obtain ⟨b, hb⟩ := quantumGroupCategory.exists_braidedCategory_of_isEmpty C (s ^ C.index)
  refine ⟨b, hb, @quantumGroupCategory.isRMatrixRibbon_of_forall I _ _ C k _ _ s b
    (Iso.refl _) ((C.exists_isLongestWord_iff).1 ⟨[], C.isLongestWord_of_isEmpty []⟩)
    fun w _ X Y => ⟨?_, 𝟙 X, ?_, ?_⟩⟩
  · obtain ⟨c, hc, e⟩ := hb X Y
    exact ⟨c, hc.trans (RestrictedUq.braiding_of_isEmpty C s _ _ w).symm, e⟩
  · exact (RestrictedUq.twist_of_isEmpty C s _ w).symm
  · exact ((quantumGroupCategory.functor C (s ^ C.index)).map_id _).symm

/-- In rank zero the identity is the only twist of the R-matrix: an automorphism of the identity
functor that forms, with some braiding, the ribbon structure of the R-matrix is the identity. -/
theorem eq_refl_of_isRMatrixRibbon_of_isEmpty
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (h : quantumGroupCategory.IsRMatrixRibbon C s θ) :
    θ = Iso.refl (𝟭 (quantumGroupCategory C (s ^ C.index))) := by
  obtain ⟨b, -, hb⟩ := exists_isRMatrixRibbon_of_isEmpty C s
  exact (isRMatrixRibbon_unique C s _ b θ _ h hb).2

end RankZero

section RankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The category of quantum `sl₂` at `q = s ^ 2`: the category of the quantum group of type
`A₁` at `s ^ D`, where `D = 2` is the determinant of the Cartan matrix. -/
noncomputable abbrev sl2Category :=
  quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)

/-- The natural module of quantum `sl₂` at `q = s ^ 2`, the Weyl module of highest weight `1`,
is an object of the category of the quantum group. -/
abbrev NaturalIsObject : Prop :=
  quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)
    (rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1)

/-- The class of the natural module in the category of quantum `sl₂` at `q = s ^ 2`. -/
noncomputable abbrev naturalObj (h : NaturalIsObject s) : sl2Category s :=
  (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).obj
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩

/-- Quantum `sl₂` at `q = s ^ 2`, for every unit `s` of a field of characteristic zero, roots
of unity included: the category of the quantum group has the ribbon structure of the R-matrix.
The braidings and the twists of the R-matrix of the tensor products of tilting modules, along
the one-letter word, are isomorphisms of modules, natural in the modules, and the braidings
satisfy the two hexagon identities; their classes are the braiding and the twist. -/
theorem exists_isRMatrixRibbon_typeA_one :
    ∃ (b : BraidedCategory (sl2Category s)) (θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)),
      @quantumGroupCategory.IsRMatrixRibbon (Fin 1) _ _ (CartanDatum.typeA 1) k _ _ s b θ := by
  let _ := quantumGroupCategory.rankOneBraidedCategory s
  exact ⟨TensorIdeal.Quotient.braidedCategory _,
    TensorIdeal.Quotient.natIsoId _ (quantumGroupCategory.rankOneTwist s),
    isRMatrixRibbon_quotient (CartanDatum.typeA 1) s
      ((CartanDatum.exists_isLongestWord_iff _).1 ⟨[0], CartanDatum.isLongestWord_singleton _ 0⟩)
      (quantumGroupCategory.rankOneTwist s)
      fun w hw X Y => by
        obtain rfl := CartanDatum.eq_singleton_of_isLongestWord _ hw
        exact ⟨rfl, rfl⟩⟩

/-- Quantum `sl₂` at `q = s ^ 2`, at every unit `s`: the classes of the braidings and of the
twists of the tensor products of tilting modules along the one-letter word are the ribbon
structure of the category of the quantum group, an explicit one. -/
theorem isRMatrixRibbon_rankOne :
    letI := quantumGroupCategory.rankOneBraidedCategory s
    @quantumGroupCategory.IsRMatrixRibbon (Fin 1) _ _ (CartanDatum.typeA 1) k _ _ s
      (TensorIdeal.Quotient.braidedCategory _)
      (TensorIdeal.Quotient.natIsoId _ (quantumGroupCategory.rankOneTwist s)) :=
  letI := quantumGroupCategory.rankOneBraidedCategory s
  isRMatrixRibbon_quotient (CartanDatum.typeA 1) s
    ((CartanDatum.exists_isLongestWord_iff _).1 ⟨[0], CartanDatum.isLongestWord_singleton _ 0⟩)
    (quantumGroupCategory.rankOneTwist s)
    fun w hw X Y => by
      obtain rfl := CartanDatum.eq_singleton_of_isLongestWord _ hw
      exact ⟨rfl, rfl⟩

/-- For quantum `sl₂` at `q = s ^ 2`, the twist of the R-matrix at the class of the natural
module, the Weyl module of highest weight `1`, is the scalar `s ^ 3 = q^(3/2)`, the value
`q^(x, x + 2ρ)` at its highest weight. -/
theorem twist_app_rankOneWeyl_one [BraidedCategory (sl2Category s)]
    {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (h : NaturalIsObject s) :
    θ.hom.app (naturalObj s h) = (s : k) ^ 3 • 𝟙 (naturalObj s h) := by
  obtain ⟨t, ht, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩).2
  have ht' : t = (s : k) ^ 3 • 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    rw [ht]
    exact RestrictedUq.twist_typeA_one_natural k s _ Nat.cast_one
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  rw [e, ht']
  exact ((quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s`, the natural module is an object of the
category of the quantum group, and the twist of the R-matrix at its class is the scalar `s ^ 3`:
the condition of the preceding test, that the natural module be an object, always holds. -/
theorem exists_twist_app_rankOneWeyl_one [BraidedCategory (sl2Category s)]
    {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    ∃ h : NaturalIsObject s, θ.hom.app (naturalObj s h) = (s : k) ^ 3 • 𝟙 (naturalObj s h) :=
  ⟨QuantumGroupCategorySanity.tilting_rankOneWeyl_one _, twist_app_rankOneWeyl_one s hθ _⟩

/-- For quantum `sl₂` at `q = s ^ 2`, the braiding `c` of the R-matrix of the class of the
natural module with itself satisfies the Hecke relation `c ∘ c = (s - s⁻³) c + s⁻² 1`, that is
`(c - s) (c + s⁻³) = 0`: its eigenvalues are `s = q^(1/2)` and `-s⁻³ = -q^(-3/2)`, not their
inverses. -/
theorem braiding_rankOneWeyl_one_hecke [BraidedCategory (sl2Category s)]
    {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (h : NaturalIsObject s) :
    (β_ (naturalObj s h) (naturalObj s h)).hom ≫ (β_ (naturalObj s h) (naturalObj s h)).hom =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • (β_ (naturalObj s h) (naturalObj s h)).hom +
        ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 (naturalObj s h ⊗ naturalObj s h) := by
  obtain ⟨b, hb, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩).1
  have hb' : b ≫ b = ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • b + ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 _ := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    change b.hom.1 ∘ₗ b.hom.1 =
      ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) • b.hom.1 + ((s⁻¹ : kˣ) : k) ^ 2 • LinearMap.id
    rw [hb]
    exact RestrictedUq.braiding_typeA_one_natural_hecke k s _ Nat.cast_one
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Additive := TensorIdeal.quotientFunctor_additive _
  have key := congrArg (quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map hb'
  rw [Functor.map_comp, Functor.map_add, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id] at key
  rw [e]
  exact key

/-- For quantum `sl₂` at `q = s ^ 2` with `[2] = s ^ 2 + s ^ (-2) ≠ 0` and
`(s - s⁻³)² ≠ (1 - s⁻²)²`, the braiding of the R-matrix is not a symmetry: the square of the
braiding of the class of the natural module with itself is not the identity. -/
theorem braiding_rankOneWeyl_one_comp_self_ne [BraidedCategory (sl2Category s)]
    {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (h : NaturalIsObject s)
    (hs : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 ≠ (1 - ((s⁻¹ : kˣ) : k) ^ 2) ^ 2)
    (h2 : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) ≠ 0) :
    (β_ (naturalObj s h) (naturalObj s h)).hom ≫ (β_ (naturalObj s h) (naturalObj s h)).hom ≠
      𝟙 (naturalObj s h ⊗ naturalObj s h) := by
  obtain ⟨b, hb, e⟩ := (hθ.forall_isLongestWord [0] (CartanDatum.isLongestWord_singleton _ 0)
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩
    ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩).1
  have hb' : b = (quantumGroupCategory.rankOneBraiding s
      ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩
      ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩).hom := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    exact hb
  rw [e, hb']
  exact fun hc => quantumGroupCategory.map_rankOneBraiding_natural_comp_self_ne s hs h2 h
    (((quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).map_comp _ _).trans hc)

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s`, the ribbon structure of the R-matrix
obeys the law of a twist: a braiding `c` and an automorphism `θ` of the identity functor that
form the ribbon structure of the R-matrix satisfy `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`
for all objects `X` and `Y`. -/
theorem isTwist_of_isRMatrixRibbon_typeA_one [BraidedCategory (sl2Category s)]
    {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    TensorCat.IsTwist θ := by
  intro X Y
  have hw := CartanDatum.isLongestWord_singleton (CartanDatum.typeA 1) 0
  obtain ⟨b, hb, eb⟩ := (hθ.forall_isLongestWord [0] hw X.as Y.as).1
  obtain ⟨b', hb', eb'⟩ := (hθ.forall_isLongestWord [0] hw Y.as X.as).1
  obtain ⟨tX, htX, eX⟩ := (hθ.forall_isLongestWord [0] hw X.as X.as).2
  obtain ⟨tY, htY, eY⟩ := (hθ.forall_isLongestWord [0] hw Y.as Y.as).2
  obtain ⟨t, ht, e⟩ := (hθ.forall_isLongestWord [0] hw (X.as ⊗ Y.as) (X.as ⊗ Y.as)).2
  have key : t = b ≫ b' ≫ (tX ⊗ₘ tY) := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    change t.hom.1 = TensorProduct.map tX.hom.1 tY.hom.1 ∘ₗ b'.hom.1 ∘ₗ b.hom.1
    rw [ht, hb, hb', htX, htY]
    exact RestrictedUq.twist_typeA_one_tensorRep s
      (quantumGroupCategory.isTypeOne_of_tilting _ _ X.as.property)
      (quantumGroupCategory.isTypeOne_of_tilting _ _ Y.as.property)
  have key' := congrArg (quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map key
  have hten : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).map (tX ⊗ₘ tY) =
      (quantumGroupCategory.functor (CartanDatum.typeA 1)
          (s ^ (CartanDatum.typeA 1).index)).map tX ⊗ₘ
        (quantumGroupCategory.functor (CartanDatum.typeA 1)
          (s ^ (CartanDatum.typeA 1).index)).map tY :=
    TensorIdeal.quotientFunctor_map_tensorHom _ tX tY
  rw [Functor.map_comp, Functor.map_comp, hten, ← eb, ← eb', ← eX, ← eY] at key'
  exact e.trans key'

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s`, the ribbon structure of the R-matrix
is a ribbon structure, whatever duals are chosen: a braiding and an automorphism `θ` of the
identity functor that form the ribbon structure of the R-matrix satisfy the law of a twist, and
the component of `θ` at the dual of an object is the dual of its component at the object. -/
theorem isRibbon_of_isRMatrixRibbon_typeA_one [BraidedCategory (sl2Category s)]
    [r : RightRigidCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    TensorCat.IsRibbon θ := by
  have hd : ∀ M, quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) M →
      quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Mᘁ := by
    rw [QuantumGroupCategorySanity.tilting_eq_isTilting]
    exact Fact.out
  have : Fact (∀ M, quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) M →
      quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Mᘁ) :=
    ⟨hd⟩
  let _ := quantumGroupCategory.rankOneBraidedCategory s
  have hup := RestrictedUq.isRibbon_pivotalTwist_typeA_one s
    (quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))
    (fun _ h => quantumGroupCategory.isTypeOne_of_tilting _ _ h)
  have hq := TensorIdeal.Quotient.isRibbon_natIsoId
    (quantumGroupCategory.negligible (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))
    _ hup
  have h0 := isRMatrixRibbon_quotient (CartanDatum.typeA 1) s
    ((CartanDatum.exists_isLongestWord_iff _).1 ⟨[0], CartanDatum.isLongestWord_singleton _ 0⟩)
    (TensorCat.pivotalTwist (quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).FullSubcategory pivotalIso pivotalIso_naturality)
    fun w hw X Y => by
      obtain rfl := CartanDatum.eq_singleton_of_isLongestWord _ hw
      exact ⟨rfl, RestrictedUq.pivotalTwist_hom_app_hom_val (CartanDatum.typeA 1) s _ [0]
        (fun _ => rfl) X⟩
  have hθeq := (isRMatrixRibbon_unique (CartanDatum.typeA 1) s _ _ θ _ hθ h0).2
  have hr := (@TensorCat.isRibbon_iff_of_rightRigid _ _ _ (TensorIdeal.Quotient.braidedCategory _)
    _ r _).1 hq
  exact ⟨isTwist_of_isRMatrixRibbon_typeA_one s hθ, by rw [hθeq]; exact hr.2⟩

/-- For quantum `sl₂` at `q = s ^ 2` with `s ^ 3 ≠ 1` and `[2] = s ^ 2 + s ^ (-2) ≠ 0`, the
identity automorphism of the identity functor is not the twist of the R-matrix, for any
braiding: at the class of the natural module, which is not a zero object, the twist is the
scalar `s ^ 3`. -/
theorem not_isRMatrixRibbon_refl [BraidedCategory (sl2Category s)]
    (hs : (s : k) ^ 3 ≠ 1) (h2 : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) ≠ 0) :
    ¬ quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s
      (Iso.refl (𝟭 (sl2Category s))) := fun hθ => by
  have h := QuantumGroupCategorySanity.tilting_rankOneWeyl_one (s ^ (CartanDatum.typeA 1).index)
  have e := twist_app_rankOneWeyl_one s hθ h
  have hz := QuantumGroupCategorySanity.not_isZero_obj_rankOneWeyl
    (s ^ (CartanDatum.typeA 1).index) 1 h h2
  refine hz ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  have e' : (1 - (s : k) ^ 3) • 𝟙 ((quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).obj
      ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1, h⟩) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact e
  exact (smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 (Ne.symm hs))

/-- Quantum `sl₂` at `q = s ^ 2`, at every unit `s`: the category has a ribbon structure of the
R-matrix, and for it the twist of the class of the natural module is the scalar `s ^ 3`, that is
`q^(3/2)`, and the braiding `c` of this class with itself has the Hecke relation
`c ∘ c = (s - s⁻³) c + s⁻² 1`. -/
theorem exists_isRMatrixRibbon_typeA_one_values :
    ∃ (b : BraidedCategory (sl2Category s)) (θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)),
      @quantumGroupCategory.IsRMatrixRibbon (Fin 1) _ _ (CartanDatum.typeA 1) k _ _ s b θ ∧
        ∀ h : NaturalIsObject s,
          θ.hom.app (naturalObj s h) = (s : k) ^ 3 • 𝟙 (naturalObj s h) ∧
          (@BraidedCategory.braiding _ _ _ b (naturalObj s h) (naturalObj s h)).hom ≫
              (@BraidedCategory.braiding _ _ _ b (naturalObj s h) (naturalObj s h)).hom =
            ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) •
                (@BraidedCategory.braiding _ _ _ b (naturalObj s h) (naturalObj s h)).hom +
              ((s⁻¹ : kˣ) : k) ^ 2 • 𝟙 (naturalObj s h ⊗ naturalObj s h) := by
  obtain ⟨b, θ, hθ⟩ := exists_isRMatrixRibbon_typeA_one s
  exact ⟨b, θ, hθ, fun h => ⟨@twist_app_rankOneWeyl_one _ _ _ s b θ hθ h,
    @braiding_rankOneWeyl_one_hecke _ _ _ s b θ hθ h⟩⟩

end RankOne

section RootOfUnity

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The setting of the source.  Let `C` be the Cartan datum of a simple Lie algebra with lacing
number `d` and index `D`, `κ` at least the dual Coxeter number and `s = exp(πi/(dκD))`.  Then
the category of the quantum group at the root of unity `q = s ^ D` is a fusion category, it has
the ribbon structure of the R-matrix, with duals for which it is a ribbon category, and the twist
of every simple object is `s ^ (D (x, x) + 2 D (x, ρ))` for a weight `x` of the Weyl alcove at
`dκ`. -/
theorem exists_isRMatrixRibbon_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    TensorCat.IsFusion ℂ (quantumGroupCategory C (s ^ C.index)) ∧
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsRibbon θ ∧
      ∀ X : quantumGroupCategory C (s ^ C.index), Simple X →
        ∃ x ∈ C.alcove (C.lacingNumber * κ), TensorCat.twistScalar ℂ θ X =
          ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) := by
  obtain ⟨b, r, θ, hθ, hrib⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 s
  refine ⟨(quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).1, b, r, θ, hθ, hrib,
    fun X hX => ?_⟩
  obtain ⟨x, hx, -, -, -, e⟩ :=
    quantumGroupCategory.exists_twistScalar_eq_of_eq_exp C hC hκ hs hθ X hX
  exact ⟨x, hx, e⟩

/-- Quantum `sl₂` at the primitive twelfth root of unity `s = (√3 + i)/2`, so `q = exp(πi/3)`,
the level `1`: the category of the quantum group has the ribbon structure of the R-matrix, and
for it the twist of the class of the natural module is not the identity and the square of the
braiding of this class with itself is not the identity. -/
theorem exists_isRMatrixRibbon_typeA_one_level_one :
    ∃ s : ℂˣ, (s : ℂ) ^ 6 = -1 ∧ (s : ℂ) ^ 2 ≠ -1 ∧
      ∃ (b : BraidedCategory (sl2Category s)) (θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s))
        (h : NaturalIsObject s),
        @quantumGroupCategory.IsRMatrixRibbon (Fin 1) _ _ (CartanDatum.typeA 1) ℂ _ _ s b θ ∧
        θ.hom.app (naturalObj s h) ≠ 𝟙 (naturalObj s h) ∧
        (@BraidedCategory.braiding _ _ _ b (naturalObj s h) (naturalObj s h)).hom ≫
          (@BraidedCategory.braiding _ _ _ b (naturalObj s h) (naturalObj s h)).hom ≠
            𝟙 (naturalObj s h ⊗ naturalObj s h) := by
  have h4 : (⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ) ^ 4 = (⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ) ^ 2 - 1 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h2 : (⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ) ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
      apply Complex.ext <;> simp [pow_two] <;> nlinarith [h3]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
    apply Complex.ext <;> simp [pow_two] <;> nlinarith [h3]
  have h0 : (⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ) ≠ 0 := fun h => by
    simpa using congrArg Complex.im h
  let s : ℂˣ := Units.mk0 _ h0
  have h4' : (s : ℂ) ^ 4 = (s : ℂ) ^ 2 - 1 := h4
  have h6 : (s : ℂ) ^ 6 = -1 := by linear_combination ((s : ℂ) ^ 2 + 1) * h4'
  have h2' : (s : ℂ) ^ 2 ≠ -1 := fun h => by
    have : (3 : ℂ) = 0 := by linear_combination h4' - ((s : ℂ) ^ 2 - 2) * h
    norm_num at this
  have hi : (s : ℂ) * ((s⁻¹ : ℂˣ) : ℂ) = 1 := s.mul_inv
  have hs3 : (s : ℂ) ^ 3 ≠ 1 := fun h => by
    have : (2 : ℂ) = 0 := by linear_combination h6 - ((s : ℂ) ^ 3 + 1) * h
    norm_num at this
  have hq : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) = 1 := by
    have h : ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) := rfl
    rw [h, qInt_natCast, CartanDatum.index_typeA_one]
    simp [Finset.sum_range_succ]
    have h5 : (((s : ℂ) ^ 2)⁻¹) = 1 - (s : ℂ) ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -h4'
    rw [h5]
    ring
  have hq0 : qInt (s ^ (CartanDatum.typeA 1).index) ((1 : ℕ) + 1 : ℤ) ≠ 0 := by
    rw [hq]
    exact one_ne_zero
  have hH : ((s : ℂ) - ((s⁻¹ : ℂˣ) : ℂ) ^ 3) ^ 2 ≠ (1 - ((s⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
    intro e
    have e1 : (s : ℂ) ^ 6 * ((s : ℂ) - ((s⁻¹ : ℂˣ) : ℂ) ^ 3) ^ 2 = ((s : ℂ) ^ 4 - 1) ^ 2 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp
    have e2 : (s : ℂ) ^ 6 * (1 - ((s⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 =
        (s : ℂ) ^ 2 * ((s : ℂ) ^ 2 - 1) ^ 2 := by
      rw [Units.val_inv_eq_inv_val]
      field_simp
    rw [e] at e1
    have e3 : (s : ℂ) ^ 2 * ((s : ℂ) ^ 2 - 1) ^ 2 = ((s : ℂ) ^ 4 - 1) ^ 2 := e2.symm.trans e1
    rw [h4'] at e3
    have : (s : ℂ) ^ 2 = 1 := by
      linear_combination (1 / 2 : ℂ) * e3 - (((s : ℂ) ^ 2 - 2) / 2) * h4'
    rw [show (s : ℂ) ^ 6 = ((s : ℂ) ^ 2) ^ 3 by ring, this] at h6
    norm_num at h6
  obtain ⟨b, θ, hθ⟩ := exists_isRMatrixRibbon_typeA_one s
  have hV := QuantumGroupCategorySanity.tilting_rankOneWeyl_one (s ^ (CartanDatum.typeA 1).index)
  refine ⟨s, h6, h2', b, θ, hV, hθ, fun e => ?_,
    @braiding_rankOneWeyl_one_comp_self_ne _ _ _ s b θ hθ hV hH hq0⟩
  refine QuantumGroupCategorySanity.not_isZero_obj_rankOneWeyl
    (s ^ (CartanDatum.typeA 1).index) 1 hV hq0 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  have e' := (@twist_app_rankOneWeyl_one _ _ _ s b θ hθ hV).symm.trans e
  have e'' : ((s : ℂ) ^ 3 - 1) • 𝟙 (naturalObj s hV) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact e'
  exact (smul_eq_zero.1 e'').resolve_left (sub_ne_zero.2 hs3)

end RootOfUnity

section Duality

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The category that carries the ribbon structure of the R-matrix at the parameter `s`: the
category of the quantum group at `s ^ D`. -/
noncomputable abbrev ribbonCategory :=
  quantumGroupCategory C (s ^ C.index)

/-- The tensor products of tilting modules at `s ^ D`, with the homomorphisms of modules. -/
abbrev TiltingProduct :=
  (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory

/-- The class of a tensor product of tilting modules in the category of the quantum group. -/
noncomputable abbrev classOf (X : TiltingProduct C s) : ribbonCategory C s :=
  (quantumGroupCategory.functor C (s ^ C.index)).obj X

/-- The tilting modules at `s ^ D` contain the trivial representation and are closed under
tensor products and duals. -/
abbrev TiltingClosed : Prop :=
  (isTilting C (s ^ C.index)).IsMonoidal ∧
    ∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ

/-- The duality morphisms of the source: the functor to the category of the quantum group
carries every duality between two tensor products `X` and `Y` of tilting modules, a coevaluation
`𝟙 ⟶ X ⊗ Y` and an evaluation `Y ⊗ X ⟶ 𝟙` that satisfy the two triangle identities, to a
duality of the classes, whose coevaluation and evaluation are the classes of the two maps.  No
braiding and no twist enter: the functor to a quotient by a tensor ideal is monoidal. -/
theorem exists_exactPairing_classOf (X Y : TiltingProduct C s) (p : ExactPairing X Y) :
    ∃ e : ExactPairing (classOf C s X) (classOf C s Y),
      e.coevaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map p.coevaluation' ∧
        e.evaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map p.evaluation' :=
  TensorIdeal.exists_exactPairing_quotientFunctor_obj _ p

/-- The duality of a module passes to its class: when the dual `X*` of a tensor product `X` of
tilting modules is again a tensor product of tilting modules, the classes of the coevaluation
and of the evaluation of the module `X` are the coevaluation and the evaluation of a duality of
the class of `X` with the class of `X*`. -/
theorem exists_exactPairing_classOf_rightDual (X : TiltingProduct C s)
    (h : quantumGroupCategory.tilting C (s ^ C.index) (X.objᘁ)) :
    ∃ e : ExactPairing (classOf C s X) (classOf C s ⟨X.objᘁ, h⟩),
      e.coevaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map
          (ObjectProperty.homMk (η_ X.obj (X.objᘁ)) :
            𝟙_ (TiltingProduct C s) ⟶ X ⊗ ⟨X.objᘁ, h⟩) ∧
        e.evaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map
          (ObjectProperty.homMk (ε_ X.obj (X.objᘁ)) :
            (⟨X.objᘁ, h⟩ : TiltingProduct C s) ⊗ X ⟶ 𝟙_ _) :=
  exists_exactPairing_classOf C s X ⟨X.objᘁ, h⟩
    { coevaluation' := ObjectProperty.homMk (η_ X.obj (X.objᘁ))
      evaluation' := ObjectProperty.homMk (ε_ X.obj (X.objᘁ))
      coevaluation_evaluation' := by
        ext
        exact ExactPairing.coevaluation_evaluation X.obj (X.objᘁ)
      evaluation_coevaluation' := by
        ext
        exact ExactPairing.evaluation_coevaluation X.obj (X.objᘁ) }

/-- Under the same condition, for every choice of duals of the category of the quantum group,
the dual of the class of a module is isomorphic to the class of the dual of the module. -/
theorem nonempty_rightDual_iso_classOf_rightDual [RightRigidCategory (ribbonCategory C s)]
    (X : TiltingProduct C s) (h : quantumGroupCategory.tilting C (s ^ C.index) (X.objᘁ)) :
    Nonempty ((classOf C s X)ᘁ ≅ classOf C s ⟨X.objᘁ, h⟩) := by
  obtain ⟨e, -, -⟩ := exists_exactPairing_classOf_rightDual C s X h
  exact ⟨rightDualIso inferInstance e⟩

/-- The category of the quantum group has duals as soon as the tilting modules contain the
trivial representation and are closed under tensor products and duals: every object has a dual,
the class of the dual module. -/
theorem nonempty_rightRigidCategory_of_tiltingClosed (hc : TiltingClosed C s) :
    Nonempty (RightRigidCategory (ribbonCategory C s)) := by
  have := hc.1
  have hd : ∀ M, quantumGroupCategory.tilting C (s ^ C.index) M →
      quantumGroupCategory.tilting C (s ^ C.index) Mᘁ := by
    rw [QuantumGroupCategorySanity.tilting_eq_isTilting]
    exact hc.2
  exact ⟨{ rightDual := fun A =>
    { rightDual := classOf C s ⟨A.as.objᘁ, hd _ A.as.property⟩
      exact := (exists_exactPairing_classOf_rightDual C s A.as (hd _ A.as.property)).choose } }⟩

/-- For quantum `sl₂` at `q = s ^ 2`, at every parameter `s`, the tilting modules contain the
trivial representation and are closed under tensor products and duals: the category of the
quantum group has duals, and the dual of the class of a tensor product of tilting modules is
the class of its dual, whatever duals are chosen. -/
theorem nonempty_rightDual_iso_classOf_rightDual_typeA_one {k : Type u} [Field k] [Algebra ℚ k]
    (s : kˣ) :
    Nonempty (RightRigidCategory (sl2Category s)) ∧
      ∀ [RightRigidCategory (sl2Category s)] (X : TiltingProduct (CartanDatum.typeA 1) s),
        ∃ h : quantumGroupCategory.tilting (CartanDatum.typeA 1)
            (s ^ (CartanDatum.typeA 1).index) (X.objᘁ),
          Nonempty ((classOf (CartanDatum.typeA 1) s X)ᘁ ≅
            classOf (CartanDatum.typeA 1) s ⟨X.objᘁ, h⟩) := by
  have hd : ∀ M, quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) M →
      quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Mᘁ := by
    rw [QuantumGroupCategorySanity.tilting_eq_isTilting]
    exact Fact.out
  exact ⟨nonempty_rightRigidCategory_of_tiltingClosed (CartanDatum.typeA 1) s
    ⟨inferInstance, Fact.out⟩, fun X => ⟨hd _ X.property,
      nonempty_rightDual_iso_classOf_rightDual (CartanDatum.typeA 1) s X _⟩⟩

/-- The condition that the coevaluation and the evaluation form a duality is needed: in the
category of the quantum group the class of the zero map is not the coevaluation of a duality of
the unit object with itself, so not every pair of homomorphisms of modules is carried to a
duality of the classes. -/
theorem not_exists_exactPairing_unit_coevaluation_zero :
    ¬ ∃ e : ExactPairing (classOf C s (𝟙_ (TiltingProduct C s)))
        (classOf C s (𝟙_ (TiltingProduct C s))),
      e.coevaluation' = (quantumGroupCategory.functor C (s ^ C.index)).map
        (0 : 𝟙_ (TiltingProduct C s) ⟶ 𝟙_ (TiltingProduct C s) ⊗ 𝟙_ (TiltingProduct C s)) := by
  rintro ⟨e, he⟩
  have : (quantumGroupCategory.functor C (s ^ C.index)).Additive :=
    TensorIdeal.quotientFunctor_additive _
  exact quantumGroupCategory.id_unit_ne_zero C (s ^ C.index)
    (e.id_eq_zero_of_coevaluation_eq_zero
      (he.trans ((quantumGroupCategory.functor C (s ^ C.index)).map_zero _ _)))

end Duality

section Trace

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s`, the trace of the ribbon structure of
the R-matrix is the quantum trace, whatever duals are chosen: for a braiding and an
automorphism `θ` of the identity functor that form the ribbon structure of the R-matrix, the
trace of the class of an endomorphism `f` of a tensor product `X` of tilting modules is the
trace of the action of `K_{2ρ}` composed with `f`, the trace by which the negligible morphisms
are defined. -/
theorem ribbonTrace_of_isRMatrixRibbon_typeA_one [b : BraidedCategory (sl2Category s)]
    [r : RightRigidCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (X : TiltingProduct (CartanDatum.typeA 1) s) (f : X ⟶ X) :
    TensorCat.ribbonTrace θ ((quantumGroupCategory.functor (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index)).map f) =
      quantumGroupCategory.trace (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) X f •
        𝟙 (𝟙_ (sl2Category s)) := by
  have hd : ∀ M, quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) M →
      quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Mᘁ := by
    rw [QuantumGroupCategorySanity.tilting_eq_isTilting]
    exact Fact.out
  have : Fact (∀ M, quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) M →
      quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Mᘁ) :=
    ⟨hd⟩
  let _ := quantumGroupCategory.rankOneBraidedCategory s
  have h0 := isRMatrixRibbon_quotient (CartanDatum.typeA 1) s
    ((CartanDatum.exists_isLongestWord_iff _).1 ⟨[0], CartanDatum.isLongestWord_singleton _ 0⟩)
    (TensorCat.pivotalTwist (quantumGroupCategory.tilting (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).FullSubcategory pivotalIso pivotalIso_naturality)
    fun w hw X Y => by
      obtain rfl := CartanDatum.eq_singleton_of_isLongestWord _ hw
      exact ⟨rfl, RestrictedUq.pivotalTwist_hom_app_hom_val (CartanDatum.typeA 1) s _ [0]
        (fun _ => rfl) X⟩
  obtain ⟨rfl, hθeq⟩ := isRMatrixRibbon_unique (CartanDatum.typeA 1) s _ _ θ _ hθ h0
  rw [hθeq]
  refine (@TensorCat.ribbonTrace_eq_of_rightRigid _ _ _ (TensorIdeal.Quotient.braidedCategory _)
    r (quantumGroupCategory.negligible (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).quotientRightRigid _ _ _).trans ?_
  refine (TensorIdeal.Quotient.ribbonTrace_natIsoId_pivotalTwist
    (quantumGroupCategory.negligible (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))
    f).trans ?_
  have hup : PivotalCategoryB.rightTrace f =
      quantumGroupCategory.trace (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) X f •
        𝟙 (𝟙_ (TiltingProduct (CartanDatum.typeA 1) s)) := by
    ext : 1
    exact Hopf.FDRep.rightTrace_eq (RestrictedUq.isPivotalElem_K_twoRho (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index) Fact.out) f.hom
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).Linear k := TensorIdeal.quotientFunctor_linear _
  rw [hup]
  exact ((quantumGroupCategory.functor (CartanDatum.typeA 1)
    (s ^ (CartanDatum.typeA 1).index)).map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- The quantum dimension formula for quantum `sl₂` at `q = s ^ 2`, at every unit `s` and for
every choice of duals: for the ribbon structure of the R-matrix, the dimension of the class of a
tensor product `X` of tilting modules is the trace of the action of `K_{2ρ}` on `X`. -/
theorem ribbonDim_classOf_of_isRMatrixRibbon_typeA_one [BraidedCategory (sl2Category s)]
    [RightRigidCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (X : TiltingProduct (CartanDatum.typeA 1) s) :
    TensorCat.ribbonDim θ (classOf (CartanDatum.typeA 1) s X) =
      quantumGroupCategory.trace (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) X
        (𝟙 X) • 𝟙 (𝟙_ (sl2Category s)) := by
  have e := ribbonTrace_of_isRMatrixRibbon_typeA_one s hθ X (𝟙 X)
  rw [CategoryTheory.Functor.map_id] at e
  exact e

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s` and for every choice of duals, the
dimension of the class of the Weyl module of highest weight `n`, when this module is an object
of the category, is the quantum integer `[n + 1]` at `q` for the ribbon structure of the
R-matrix. -/
theorem ribbonDim_rankOneWeyl_of_isRMatrixRibbon [BraidedCategory (sl2Category s)]
    [RightRigidCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) (n : ℕ)
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)
      (rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) n)) :
    TensorCat.ribbonDim θ (classOf (CartanDatum.typeA 1) s
        ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) n, h⟩) =
      qInt (s ^ (CartanDatum.typeA 1).index) ((n : ℤ) + 1) • 𝟙 (𝟙_ (sl2Category s)) := by
  rw [ribbonDim_classOf_of_isRMatrixRibbon_typeA_one s hθ,
    quantumGroupCategory.trace_id_rankOneWeyl]

/-- For quantum `sl₂` at `q = s ^ 2`, at every unit `s` and for every choice of duals, the
dimension of the ribbon structure of the R-matrix is multiplicative: the dimension of a tensor
product of two objects is the product of their dimensions. -/
theorem ribbonDim_tensor_of_isRMatrixRibbon_typeA_one [BraidedCategory (sl2Category s)]
    [RightRigidCategory (sl2Category s)] {θ : 𝟭 (sl2Category s) ≅ 𝟭 (sl2Category s)}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ)
    (A B : sl2Category s) :
    TensorCat.ribbonDim θ (A ⊗ B) = TensorCat.ribbonDim θ A * TensorCat.ribbonDim θ B := by
  have eA : TensorCat.ribbonDim θ A = _ :=
    ribbonDim_classOf_of_isRMatrixRibbon_typeA_one s hθ A.as
  have eB : TensorCat.ribbonDim θ B = _ :=
    ribbonDim_classOf_of_isRMatrixRibbon_typeA_one s hθ B.as
  have eAB := ribbonDim_classOf_of_isRMatrixRibbon_typeA_one s hθ (A.as ⊗ B.as)
  rw [quantumGroupCategory.trace_id_tensor] at eAB
  refine eAB.trans ?_
  change _ = TensorCat.ribbonDim θ B ≫ TensorCat.ribbonDim θ A
  rw [eA, eB, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]

end Trace

section Weyl

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The quantum dimension formula for a simple Lie algebra: for the ribbon structure of the
R-matrix at a complex unit `s`, with any duals, the dimension of the class of the tilting module
of a weight `x` of the Weyl alcove, times Weyl's product at `ρ`, is Weyl's product at `x + ρ`.
Neither factor is zero, so the dimension is Weyl's
quotient `∏_{α > 0} [(x + ρ, α)] / [(ρ, α)]` and is not zero. -/
theorem ribbonScalarDim_mul_qWeylProduct (hC : C.IsSimple) (s : ℂˣ)
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : TiltingProduct C s} (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    TensorCat.ribbonScalarDim ℂ θ (classOf C s T) * C.qWeylProduct (s ^ C.index) C.rho =
      C.qWeylProduct (s ^ C.index) (x + C.rho) ∧
      C.qWeylProduct (s ^ C.index) C.rho ≠ 0 ∧
      TensorCat.ribbonScalarDim ℂ θ (classOf C s T) ≠ 0 := by
  have e : TensorCat.ribbonScalarDim ℂ θ (classOf C s T) * C.qWeylProduct (s ^ C.index) C.rho =
      C.qWeylProduct (s ^ C.index) (x + C.rho) := by
    rw [quantumGroupCategory.ribbonScalarDim_functor_obj C s hθ T]
    exact quantumGroupCategory.trace_id_mul_qWeylProduct C hC _ hx hT
  have h := mul_ne_zero_iff.1
    (e.symm ▸ C.qWeylProduct_add_rho_ne_zero_of_mem_alcove (s ^ C.index) hC hx)
  exact ⟨e, h.2, h.1⟩

/-- The law of signs: Weyl's quotient at a weight `v · x` of the orbit of a weight `x` of the
alcove under the dot action of the affine Weyl group is the sign of `v` times the dimension of
the class of the tilting module of `x`. -/
theorem ribbonScalarDim_dotAction (hC : C.IsSimple) (s : ℂˣ)
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : TiltingProduct C s} (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    {v : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (hv : v ∈ C.affineWeylGroup (orderOf ((s ^ C.index) ^ 2))) :
    C.qWeylProduct (s ^ C.index) (C.dotAction v x + C.rho) =
      (((LinearEquiv.det v.linear : ℤˣ) : ℤ) : ℂ) *
        (TensorCat.ribbonScalarDim ℂ θ (classOf C s T) *
          C.qWeylProduct (s ^ C.index) C.rho) := by
  rw [(ribbonScalarDim_mul_qWeylProduct C hC s hθ hx hT).1,
    C.qWeylProduct_dotAction_add_rho (s ^ C.index) hC.1 hv x]

/-- Transparency: for a simply laced Lie algebra at `s = exp(πi/(κD))`, with `κ` prime to `D`,
the braiding of the R-matrix has no transparent simple object with integer weights but the unit:
an object of that kind that centralizes all objects with integer weights is the unit object. -/
theorem nonempty_iso_unit_of_centralizer (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) (hco : (C.lacingNumber * κ).Coprime C.index.natAbs) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    {X : quantumGroupCategory C (s ^ C.index)} (hX : Simple X)
    (hP : quantumGroupCategory.integerWeight C (s ^ C.index) X)
    (hcen : TensorCat.centralizer (quantumGroupCategory.integerWeight C (s ^ C.index)) X) :
    Nonempty (X ≅ 𝟙_ (quantumGroupCategory C (s ^ C.index))) :=
  quantumGroupCategory.nonempty_iso_unit_of_centralizer_integerWeight C hC hd hκ hco hs hθ hX hP
    hcen

end Weyl

end QuantumGroupRibbonSanity

end Tilting
