/-
Tests of the renormalised invariant of closed coloured ribbon graphs.
-/
import Canon.RibbonDiagram.Renormalized
import Canon.CGP.Witnesses.HopfLink
import Canon.Lemmas.CGP.BraidClosure
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.Lemmas.ModifiedTrace.Ambidextrous
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.Pivotal.Ribbon
import Canon.ModifiedTrace.Sanity
import Canon.RibbonDiagram.Basic.Sanity

/-!
# Tests for the renormalised invariant

The closed diagrams used are closures of diagrams with one incoming and one outgoing end: the
unknot (the closure of one strand), the unknot with a full twist, and the closure of a coupon.

General tests, in any linear braided category with duals.

* Values, for a right trace `t` on an ideal: the unknot coloured by an object `V` of the ideal
  has the value `t_V (id)`, the modified dimension of `V`; with a full twist it has the value
  `t_V (θ_V)`; the closure of a coupon coloured by `f` has the value `t_V (f)`.
* A value is a value with respect to a right trace on an ideal of a ribbon category: a family
  of linear forms that is not one gives no value.
* The closure of `T` has no other value than `t_V (F(T))`, and the strand may be cut at another
  point.
* A closed diagram has a value if and only if one of its edges is coloured in the ideal, and then
  it has exactly one: `F'` is a function on the admissible diagrams.
* For the usual trace on the ideal of all objects of a ribbon category the renormalised
  invariant is the usual one: the only possible value on `L` is the value `F(L)` of the
  Reshetikhin–Turaev functor.
* Values pass to isotopic diagrams, to traces on larger ideals and to multiples of the trace.
* There is no value on the empty diagram, none for the empty class, and none on an unknot whose
  colour is not in the ideal.
* For the invariant at a simple colour `V` with a scalar `d`, in a ribbon category: the unknot
  coloured by `V` has the value `d`, the closure of every `T` has a value, `d * c` when
  `F(T) = c • id`, and `T` determines it; values pass to isotopic diagrams, an unknot of another
  colour has no value, and every value is a value of the invariant of a right trace with
  `t_V (id) = d`; there is no value for a twist that is not a ribbon structure, and none at a
  colour that is not simple, in particular at the zero space and at the plane.
* The independence of the cut: values at an ambidextrous colour, and at two colours whose scalars
  come from one right trace, agree; at two isomorphic colours with scalars `d` and `d'` one
  graph has both values, so that an ambidextrous pair has `d = d'` there.  An unlinked closed
  graph multiplies the value by its Reshetikhin–Turaev scalar.
* The sources' case: there is one modified trace `t` on the projective weight modules of the
  unrolled quantum group of `sl(2)`, and for it `F'(L) = t_P (F(T))` on the closed graphs with an
  edge of projective colour; the unknot coloured `V_α` has the value `d(α)`; at the colour `V_α`
  with the scalar `d(α)` the unknot has the one value `d(α)` and the Hopf link coloured `V_α`
  and `V_β` the one value `(-1) ^ (r - 1) r q ^ (α β)`; the link with the
  invariant `CGP.IsRenormalizedValue` of ribbon graphs of the cube coloured by weight modules:
  a value on a diagram is a value on every graph of the cube that it draws; the closure of a
  braid all of whose strands are coloured `V_0` has at this colour, up to the stated sign and
  framing factor, the coloured Jones polynomial of the colour `r` at the root of unity.

Tests in numbers.  In finite-dimensional vector spaces with the usual trace the closure of a
coupon has the trace of its linear map as value.  In the pointed category of the bicharacter
`2^(xy)` on `ℤ/4` with values in `ℤ/5`, with the ribbon structure `signTwist` of values
`1, 3, 1, 3` and the trace `dimFamily`, `f ↦ (-1)^x · scalar f` on the object of degree `x`, the
unknot coloured by the object of degree `1` has the one value `4 = -1`, with a positive full
twist `2 = -1 · 3`, and with a negative full twist `3 = -1 · 2`; a diagram isotopic to the
unknot has the value of the unknot; the two forms of the invariant have the same values; and
at the colour of degree `1` with a scalar `d` the unknot has the one value `d` and with a
positive full twist the one value `d · 3`.  There is no value with respect to the family
`f ↦ scalar f`, which is cyclic and not a right trace, none for the skew twist, which is not a
ribbon structure, and none for the class of the objects of degree `0`, which is not an ideal.
-/

namespace RibbonDiagramB

universe w v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example

/-! ### Values of the invariant of a right trace on an ideal -/

section Values

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- For a right trace `t` on an ideal `I`, the unknot coloured by an object `V` of `I` has the
value `t_V (id_V)`, the modified dimension of `V`: the unknot is the closure of one strand. -/
theorem isRenormalizedValue_unknot {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (P : I.FullSubcategory) :
    IsRenormalizedValue θ I t
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (P.obj, true)))) (t P (𝟙 P.obj)) :=
  ⟨ht, P.obj, P.property, RibbonDiagramB.id _, IsotopicB.refl _, rfl⟩

/-- For a right trace `t` on an ideal `I`, the unknot with a full twist, coloured by an object
`V` of `I`, has the value `t_V (θ_V)`. -/
theorem isRenormalizedValue_closure_twist {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (P : I.FullSubcategory) :
    IsRenormalizedValue θ I t
      (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (P.obj, true))))
      (t P (θ.hom.app P.obj)) :=
  ⟨ht, P.obj, P.property, RibbonDiagramB.twist _, IsotopicB.refl _, rfl⟩

/-- For a right trace `t` on an ideal `I`, the closure of a coupon coloured by an endomorphism
`f` of an object `V` of `I` has the value `t_V (f)`: every value of the trace is a value of the
invariant. -/
theorem isRenormalizedValue_closure_coupon {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (P : I.FullSubcategory) (f : P.obj ⟶ P.obj) :
    IsRenormalizedValue θ I t
      (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P.obj, true))
        (FreeMonoidalCategory.of (P.obj, true)) f)) (t P f) :=
  ⟨ht, P.obj, P.property, RibbonDiagramB.coupon _ _ f, IsotopicB.refl _, rfl⟩

/-- A value is a value with respect to a right trace on an ideal of a ribbon category: the twist
is a ribbon structure, the class is an ideal, and the linear forms are cyclic and compatible
with the right partial trace. -/
theorem IsRenormalizedValue.isRightTrace {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValue θ I t L x) : ModifiedTrace.IsRightTrace θ I t :=
  h.1

/-- A family of linear forms that is not a right trace gives no value, on any closed
diagram. -/
theorem not_isRenormalizedValue_of_not_isRightTrace {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ¬ ModifiedTrace.IsRightTrace θ I t)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) :
    ¬ IsRenormalizedValue θ I t L x :=
  fun h => ht h.1

/-- A value on a closed diagram is a value on every isotopic closed diagram. -/
theorem IsRenormalizedValue.of_isotopic {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValue θ I t L x) (hL : IsotopicB L L') : IsRenormalizedValue θ I t L' x := by
  obtain ⟨ht, V, hV, T, hT, hx⟩ := h
  exact ⟨ht, V, hV, T, hT.trans hL, hx⟩

/-- A value for a trace `t` on an ideal `I` is a value for every right trace on a larger ideal
`I'` that restricts to `t`. -/
theorem IsRenormalizedValue.mono {θ : 𝟭 C ≅ 𝟭 C} {I I' : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {t' : ∀ P : I'.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht' : ModifiedTrace.IsRightTrace θ I' t') (hI : ∀ X, I X → I' X)
    (ht : ∀ P : I.FullSubcategory, t' ⟨P.obj, hI _ P.property⟩ = t P)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValue θ I t L x) : IsRenormalizedValue θ I' t' L x := by
  obtain ⟨-, V, hV, T, hT, hx⟩ := h
  exact ⟨ht', V, hI _ hV, T, hT, by rw [ht ⟨V, hV⟩, hx]⟩

/-- Multiplying the trace by a scalar `c` gives a trace again and multiplies the values by
`c`. -/
theorem IsRenormalizedValue.smul {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValue θ I t L x) (c : k) :
    IsRenormalizedValue θ I (fun P => c • t P) L (c * x) := by
  obtain ⟨ht, V, hV, T, hT, hx⟩ := h
  refine ⟨⟨ht.1, ht.2.1, fun V W f g => ?_, fun V W hVW f => ?_⟩, V, hV, T, hT, by rw [← hx]; rfl⟩
  · simp only [LinearMap.smul_apply, ht.2.2.1 V W f g]
  · simp only [LinearMap.smul_apply, ht.2.2.2 V W hVW f]

/-- For the empty class of objects no closed diagram has a value. -/
theorem not_isRenormalizedValue_bot (θ : 𝟭 C ≅ 𝟭 C)
    (t : ∀ P : (⊥ : ObjectProperty C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) :
    ¬ IsRenormalizedValue θ ⊥ t L x := by
  rintro ⟨-, V, hV, -⟩
  exact hV

/-- The empty diagram has no value: it has no edge to cut. -/
theorem not_isRenormalizedValue_empty (θ : 𝟭 C ≅ 𝟭 C) (I : ObjectProperty C)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (x : k) :
    ¬ IsRenormalizedValue θ I t (RibbonDiagramB.id FreeMonoidalCategory.unit) x := by
  rintro ⟨-, V, hV, T, hT, -⟩
  have h := (hasAdm_iff_of_isotopic hT).1 (Or.inl (Or.inr (Or.inl hV)))
  simp [HasAdm] at h

/-- An unknot whose colour does not belong to the class has no value: no edge of it is
coloured in the class. -/
theorem not_isRenormalizedValue_unknot (θ : 𝟭 C ≅ 𝟭 C) (I : ObjectProperty C)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (V : C) (hV : ¬ I V) (x : k) :
    ¬ IsRenormalizedValue θ I t
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))) x := by
  rintro ⟨-, W, hW, T, hT, -⟩
  have h := (hasAdm_iff_of_isotopic hT).1 (Or.inl (Or.inr (Or.inl hW)))
  simp [HasAdm, Adm, closure, nestedCup, nestedCap, dualRow, hV] at h

end Values

/-! ### Traces on ideals: the value is unique -/

section Trace

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- For a right trace `t` on an ideal `I` of a ribbon category, the closure of a diagram `T`
with both ends coloured by an object `V` of `I` has exactly one value, `t_V (F(T))`: no other
cutting presentation of a closed diagram isotopic to it gives another scalar. -/
theorem isRenormalizedValue_closure_iff {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (P : I.FullSubcategory)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (P.obj, true))
      (FreeMonoidalCategory.of (P.obj, true))) (x : k) :
    IsRenormalizedValue θ I t (closure T) x ↔ x = t P (eval θ T) := by
  constructor
  · rintro ⟨-, V', hV', T', hT', rfl⟩
    obtain ⟨φ, hφ, e⟩ := exists_mem_marks_closure ht P T
    obtain ⟨φ', hφ', e'⟩ := exists_mem_marks_closure ht ⟨V', hV'⟩ T'
    rw [← e, ← e']
    exact (equiv_of_isotopic ht.1 hT' φ' hφ' φ hφ).val_eq ht _
  · rintro rfl
    exact ⟨ht, P.obj, P.property, T, IsotopicB.refl _, rfl⟩

/-- For a right trace on an ideal `I`, a closed diagram has a value if and only if it has an edge
coloured by an object of `I`, and then it has exactly one: the renormalised invariant is a
function on the admissible diagrams, as in the source. -/
theorem existsUnique_isRenormalizedValue_iff_hasAdm {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (∃! x, IsRenormalizedValue θ I t L x) ↔ HasAdm I L := by
  constructor
  · rintro ⟨x, ⟨-, V, hV, T, hT, -⟩, -⟩
    exact (hasAdm_iff_of_isotopic hT).1 (Or.inl (Or.inr (Or.inl hV)))
  · intro h
    obtain ⟨V, hV, T, hT⟩ := exists_closure_isotopic_of_hasAdm L h
    exact ⟨t ⟨V, hV⟩ (eval θ T), ⟨ht, V, hV, T, hT, rfl⟩, fun y hy =>
      (isRenormalizedValue_closure_iff ht ⟨V, hV⟩ T y).1 (hy.of_isotopic hT.symm)⟩

/-- For a right trace on an ideal, the strand may be cut at another point: the closure of `T`
followed by `T'` has the value that the cutting presentation `T'` followed by `T` gives. -/
theorem isRenormalizedValue_closure_comp_comm {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (P Q : I.FullSubcategory)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (P.obj, true))
      (FreeMonoidalCategory.of (Q.obj, true)))
    (T' : RibbonDiagramB C (FreeMonoidalCategory.of (Q.obj, true))
      (FreeMonoidalCategory.of (P.obj, true))) :
    IsRenormalizedValue θ I t (closure (T.comp T')) (t Q (eval θ (T'.comp T))) :=
  ⟨ht, P.obj, P.property, T.comp T', IsotopicB.refl _, ht.2.2.1 P Q (eval θ T) (eval θ T')⟩

/-- For the usual trace the renormalised invariant is the usual invariant.  Let the class be
that of all objects of a ribbon category and let the linear forms be the trace of endomorphisms
followed by a linear form `φ` on the endomorphisms of the unit object.  Then the only possible
value on a closed diagram `L` is `φ (F(L))`, where `F` is the Reshetikhin–Turaev functor. -/
theorem eq_eval_of_isRenormalizedValue_ribbonTrace {θ : 𝟭 C ≅ 𝟭 C}
    (φ : End (𝟙_ C) →ₗ[k] k)
    (t : ∀ P : (⊤ : ObjectProperty C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P : (⊤ : ObjectProperty C).FullSubcategory) (f : P.obj ⟶ P.obj),
      t P f = φ (ribbonTrace θ f))
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValue θ ⊤ t L x) : x = φ (eval θ L) := by
  obtain ⟨⟨hθ, -⟩, V, hV, T, hT, rfl⟩ := h
  have key : eval θ (closure T) = ribbonTrace θ (eval θ T) := by
    rw [eval_closure, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  exact (ht ⟨V, hV⟩ (eval θ T)).trans (congrArg φ (key.symm.trans (eval_eq_of_isotopic hθ hT)))

/-- For a ribbon twist the usual trace, followed by a linear form `φ` on the endomorphisms of
the unit object, is a right trace on the ideal of all objects, and the usual invariant of the
closure of `T` is a value of the renormalised invariant. -/
theorem isRenormalizedValue_ribbonTrace_closure {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (φ : End (𝟙_ C) →ₗ[k] k)
    (t : ∀ P : (⊤ : ObjectProperty C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P : (⊤ : ObjectProperty C).FullSubcategory) (f : P.obj ⟶ P.obj),
      t P f = φ (ribbonTrace θ f)) (V : C)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))) :
    IsRenormalizedValue θ ⊤ t (closure T) (φ (eval θ (closure T))) := by
  have key : eval θ (closure T) = ribbonTrace θ (eval θ T) := by
    rw [eval_closure, ribbonTrace_eq_braiding_comp_evaluation]
    rfl
  have htr : ModifiedTrace.IsRightTrace θ ⊤ t :=
    ⟨hθ, ⟨⟨fun _ _ => trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩,
      fun P Q f g => by rw [ht, ht, ribbonTrace_comm],
      fun P W h f => (ht ⟨P.obj ⊗ W, h⟩ f).trans
        ((congrArg φ (ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1 f)).trans
          (ht P (ModifiedTrace.rightPartialTrace θ W f)).symm)⟩
  exact ⟨htr, V, trivial, T, IsotopicB.refl _,
    (ht ⟨V, trivial⟩ (eval θ T)).trans (congrArg φ key.symm)⟩

end Trace

/-! ### The invariant at a colour with a scalar -/

section At

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- In a ribbon category the unknot coloured by a simple `V` has the value `d` at the colour `V`
with the scalar `d`: the strand is the identity, of scalar `1`. -/
theorem isRenormalizedValueAt_unknot {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V : C}
    (hV : ModifiedTrace.IsSimple k V) (d : k) :
    IsRenormalizedValueAt θ V d
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))) d :=
  ⟨hθ, hV, RibbonDiagramB.id _, 1, IsotopicB.refl _, (one_smul k (𝟙 V)).symm, (mul_one d).symm⟩

/-- In a ribbon category, when `F(T)` is the scalar `c`, the closure of `T` has the value
`d * c` at the colour `V` with the scalar `d`. -/
theorem isRenormalizedValueAt_closure {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V : C}
    (hV : ModifiedTrace.IsSimple k V) (d : k)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (c : k) (h : eval θ T = c • 𝟙 V) : IsRenormalizedValueAt θ V d (closure T) (d * c) :=
  ⟨hθ, hV, T, c, IsotopicB.refl _, h, rfl⟩

/-- A simple colour gives a scalar: every diagram `T` with two ends coloured by a simple `V` gives
its closure a value at `V`. -/
theorem exists_isRenormalizedValueAt_closure {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V : C}
    (hV : ModifiedTrace.IsSimple k V) (d : k)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))) :
    ∃ x, IsRenormalizedValueAt θ V d (closure T) x :=
  let ⟨c, hc⟩ := hV.2 (eval θ T)
  ⟨d * c, isRenormalizedValueAt_closure hθ hV d T c hc.symm⟩

/-- The scalar `⟨T⟩` is well defined: at a colour with a value, a diagram with both ends of this
colour has exactly one scalar. -/
theorem IsRenormalizedValueAt.existsUnique_scalar {θ : 𝟭 C ≅ 𝟭 C} {V : C} {d : k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValueAt θ V d L x)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))) :
    ∃! c : k, eval θ T = c • 𝟙 V :=
  let ⟨c, hc⟩ := h.2.1.2 (eval θ T)
  ⟨c, hc.symm, fun _ ha => h.2.1.1 (ha.symm.trans hc.symm)⟩

/-- In a ribbon category the closure of a coupon coloured by the scalar endomorphism `c • id`
of `V` has the value `d * c` at the colour `V` with the scalar `d`. -/
theorem isRenormalizedValueAt_closure_coupon {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : C)
    (hV : ModifiedTrace.IsSimple k V) (d c : k) :
    IsRenormalizedValueAt θ V d
      (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true)) (c • 𝟙 V))) (d * c) :=
  ⟨hθ, hV, RibbonDiagramB.coupon _ _ (c • 𝟙 V), c, IsotopicB.refl _, rfl, rfl⟩

/-- In a ribbon category, if the twist of `V` is the scalar `c`, the unknot with a full twist
coloured by `V` has the value `d * c` at the colour `V` with the scalar `d`. -/
theorem isRenormalizedValueAt_closure_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : C)
    (hV : ModifiedTrace.IsSimple k V) (d c : k) (hc : θ.hom.app V = c • 𝟙 V) :
    IsRenormalizedValueAt θ V d
      (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))) (d * c) :=
  ⟨hθ, hV, RibbonDiagramB.twist _, c, IsotopicB.refl _, hc, rfl⟩

/-- A value at a colour is a value in a ribbon category: the twist is a ribbon structure. -/
theorem IsRenormalizedValueAt.isRibbon {θ : 𝟭 C ≅ 𝟭 C} {V : C} {d : k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValueAt θ V d L x) : IsRibbon θ :=
  h.1

/-- A value at a colour is computed at a simple object. -/
theorem IsRenormalizedValueAt.isSimple {θ : 𝟭 C ≅ 𝟭 C} {V : C} {d : k}
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValueAt θ V d L x) : ModifiedTrace.IsSimple k V :=
  h.2.1

/-- The case excluded in the sources: at an object whose identity is zero there is no value over
a nonzero ring, as every scalar would represent the same endomorphism. -/
theorem not_isRenormalizedValueAt_of_id_eq_zero [Nontrivial k] (θ : 𝟭 C ≅ 𝟭 C) (V : C)
    (hV : 𝟙 V = 0) (d : k)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (x : k) :
    ¬ IsRenormalizedValueAt θ V d L x :=
  fun h => zero_ne_one (α := k) (h.2.1.1 (show (0 : k) • 𝟙 V = (1 : k) • 𝟙 V by
    rw [hV, smul_zero, smul_zero]))

/-- A value on a closed diagram is a value on every isotopic closed diagram. -/
theorem IsRenormalizedValueAt.of_isotopic {θ : 𝟭 C ≅ 𝟭 C} {V : C} {d : k}
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : k} (h : IsRenormalizedValueAt θ V d L x) (hL : IsotopicB L L') :
    IsRenormalizedValueAt θ V d L' x := by
  obtain ⟨hθ, hV, T, c, hT, hc, hx⟩ := h
  exact ⟨hθ, hV, T, c, hT.trans hL, hc, hx⟩

/-- An unknot of another colour `W` has no value at the colour `V`: no edge of it is coloured
by `V`. -/
theorem not_isRenormalizedValueAt_unknot (θ : 𝟭 C ≅ 𝟭 C) (V : C) (d : k) (W : C) (hW : V ≠ W)
    (x : k) :
    ¬ IsRenormalizedValueAt θ V d
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (W, true)))) x := by
  rintro ⟨-, -, T, c, hT, -⟩
  have h := (hasAdm_iff_of_isotopic (I := fun X => X = V) hT).1
    (Or.inl (Or.inr (Or.inl rfl)))
  simp [HasAdm, Adm, closure, nestedCup, nestedCap, dualRow, hW.symm] at h

/-- The two forms of the invariant agree.  If `t` is a right trace on an ideal `I`, `V` belongs
to `I` and has the modified dimension `t_V (id) = d`, then every value of the invariant at the
colour `V` with the scalar `d` is a value of the invariant of the trace `t`. -/
theorem isRenormalizedValue_of_isRenormalizedValueAt {θ : 𝟭 C ≅ 𝟭 C} {V : C} {d : k}
    {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) (hmem : I V) (hd : t ⟨V, hmem⟩ (𝟙 V) = d)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValueAt θ V d L x) : IsRenormalizedValue θ I t L x := by
  obtain ⟨-, -, T, c, hT, hc, rfl⟩ := h
  refine ⟨ht, V, hmem, T, hT, ?_⟩
  rw [hc, map_smul, hd, smul_eq_mul, mul_comm]

/-- The independence of the edge for scalars from a trace: if `V` and `W` belong to the ideal of
a right trace `t` and `d = t_V (id)`, `d' = t_W (id)`, then the values at the colour `V` and at
the colour `W` agree on isotopic closed diagrams. -/
theorem IsRenormalizedValueAt.eq_of_isRightTrace {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ I t) {V W : C} (hV : I V) (hW : I W) {d d' : k}
    (hd : t ⟨V, hV⟩ (𝟙 V) = d) (hd' : t ⟨W, hW⟩ (𝟙 W) = d')
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : IsotopicB L L') {x x' : k} (h : IsRenormalizedValueAt θ V d L x)
    (h' : IsRenormalizedValueAt θ W d' L' x') : x = x' := by
  obtain ⟨-, -, T, c, hT, hc, rfl⟩ := h
  have h1 : IsRenormalizedValue θ I t (closure T) x' :=
    (isRenormalizedValue_of_isRenormalizedValueAt ht hW hd' h').of_isotopic
      (hT.trans hL).symm
  rw [(isRenormalizedValue_closure_iff ht ⟨V, hV⟩ T x').1 h1, hc, map_smul, hd, smul_eq_mul,
    mul_comm]

/-- At two isomorphic simple colours with scalars `d` and `d'` one closed graph, the circle
through the two coupons of the isomorphism, has both values: independence of the cut edge is a
condition on the scalars, which forces `d = d'` here. -/
theorem exists_isRenormalizedValueAt_of_iso {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V W : C}
    (hV : ModifiedTrace.IsSimple k V) (hW : ModifiedTrace.IsSimple k W) (e : V ≅ W) (d d' : k) :
    ∃ L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      IsRenormalizedValueAt θ V d L d ∧ IsRenormalizedValueAt θ W d' L d' := by
  refine ⟨_, ⟨hθ, hV,
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) e.hom).comp
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (W, true))
        (FreeMonoidalCategory.of (V, true)) e.inv), 1, IsotopicB.refl _, ?_, (mul_one d).symm⟩,
    hθ, hW, _, 1, isotopic_closure_comp_comm
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (W, true))
        (FreeMonoidalCategory.of (V, true)) e.inv) _, ?_, (mul_one d').symm⟩
  · exact e.hom_inv_id.trans (one_smul k (𝟙 V)).symm
  · exact e.inv_hom_id.trans (one_smul k (𝟙 W)).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An ambidextrous colour gives an invariant: whatever the scalar `d`, the values at this colour
on isotopic closed diagrams agree, wherever they are cut on an edge of this colour. -/
theorem IsRenormalizedValueAt.eq_of_isAmbidextrous {θ : 𝟭 C ≅ 𝟭 C} {V : C}
    (hV : ModifiedTrace.IsAmbidextrous k θ V) {d : k}
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : IsotopicB L L') {x x' : k} (h : IsRenormalizedValueAt θ V d L x)
    (h' : IsRenormalizedValueAt θ V d L' x') : x = x' := by
  obtain ⟨t, ht, hn⟩ := ModifiedTrace.exists_isRightTrace_rightIdealOf θ h.1 V hV
  obtain ⟨hθ, hs, T, c, hT, hc, rfl⟩ := h
  obtain ⟨-, -, T', c', hT', hc', rfl⟩ := h'
  have h1 : IsRenormalizedValueAt θ V 1 L c :=
    ⟨hθ, hs, T, c, hT, hc, (one_mul c).symm⟩
  have h2 : IsRenormalizedValueAt θ V 1 L' c' :=
    ⟨hθ, hs, T', c', hT', hc', (one_mul c').symm⟩
  rw [h1.eq_of_isRightTrace ht (ModifiedTrace.rightIdealOf_self V)
    (ModifiedTrace.rightIdealOf_self V) (by simpa using hn 1) (by simpa using hn 1) hL h2]

/-- An unlinked closed graph multiplies the invariant by its Reshetikhin–Turaev scalar, as in
the formula `F'(T ⊔ T') = F'(T) F(T')` of the sources. -/
theorem isRenormalizedValueAt_closure_union {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V : C}
    (hV : ModifiedTrace.IsSimple k V) (d : k)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) {c a : k}
    (hT : eval θ T = c • 𝟙 V) (hL' : eval θ L' = a • 𝟙 (𝟙_ C)) :
    IsRenormalizedValueAt θ V d
      (closure ((RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).inv).comp
        ((T.tensor L').comp (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).hom))))
      (d * c * a) := by
  refine ⟨hθ, hV, _, c * a, IsotopicB.refl _, ?_, mul_assoc d c a⟩
  change (ρ_ V).inv ≫ (eval θ T ⊗ₘ eval θ L') ≫ (ρ_ V).hom = _
  have key : (c • 𝟙 V) ⊗ₘ (a • 𝟙 (𝟙_ C)) = (c * a) • 𝟙 (V ⊗ 𝟙_ C) := by
    rw [MonoidalCategory.tensorHom_def]
    simp [smul_smul, mul_comm]
  rw [hT, hL']
  erw [key, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

end At

/-! ### Values in numbers -/

section Numbers

/-- In finite-dimensional vector spaces with the trivial twist and the usual trace on all
objects, the closure of a coupon coloured by an endomorphism `f` of `V` has the value
`trace f`. -/
theorem isRenormalizedValue_closure_coupon_fgModuleCat (K : Type u) [Field K] (V : FGModuleCat K)
    (f : V ⟶ V) :
    IsRenormalizedValue (Iso.refl (𝟭 (FGModuleCat K))) ⊤
      (fun P => ModifiedTrace.fgModuleCatTrace K P.obj)
      (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true)) f))
      (LinearMap.trace K V f.hom.hom) :=
  ⟨ModifiedTrace.isRightTrace_vec K, V, trivial, _, IsotopicB.refl _, rfl⟩

/-- In the example, the unknot coloured by the object of degree `1` has exactly one value,
`4 = -1`, the modified dimension of this object. -/
theorem isRenormalizedValue_unknot_signTwist (x : ZMod 5) :
    IsRenormalizedValue signTwist ⊤ dimFamily
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true)))) x ↔ x = 4 := by
  rw [isRenormalizedValue_closure_iff ModifiedTrace.isRightTrace_dimFamily ⟨ob 1, trivial⟩]
  exact Iff.of_eq (congrArg (x = ·) (by decide))

/-- In the example, the unknot with a positive full twist coloured by the object of degree `1`
has exactly one value, `2`: the modified dimension `-1` times the value `3` of the twist. -/
theorem isRenormalizedValue_closure_twist_signTwist (x : ZMod 5) :
    IsRenormalizedValue signTwist ⊤ dimFamily
      (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true)))) x ↔ x = 2 := by
  rw [isRenormalizedValue_closure_iff ModifiedTrace.isRightTrace_dimFamily ⟨ob 1, trivial⟩]
  exact Iff.of_eq (congrArg (x = ·) (by decide))

/-- In the example, the unknot with a negative full twist coloured by the object of degree `1`
has exactly one value, `3`: the modified dimension `-1` times the inverse `2` of the twist. -/
theorem isRenormalizedValue_closure_twistInv_signTwist (x : ZMod 5) :
    IsRenormalizedValue signTwist ⊤ dimFamily
      (closure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (ob 1, true)))) x ↔ x = 3 := by
  rw [isRenormalizedValue_closure_iff ModifiedTrace.isRightTrace_dimFamily ⟨ob 1, trivial⟩]
  exact Iff.of_eq (congrArg (x = ·) (by decide))

/-- In the example, a closed diagram that is only isotopic to a closure has the values of the
closure: the unknot coloured by the object of degree `1` drawn after an empty strip, which is
not itself the closure of a diagram, has exactly the value `4`. -/
theorem isRenormalizedValue_id_comp_unknot_signTwist (x : ZMod 5) :
    IsRenormalizedValue signTwist ⊤ dimFamily
      ((RibbonDiagramB.id FreeMonoidalCategory.unit).comp
        (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true))))) x ↔ x = 4 :=
  ⟨fun h => (isRenormalizedValue_unknot_signTwist x).1 (h.of_isotopic (IsotopicB.id_comp _)),
    fun h => ((isRenormalizedValue_unknot_signTwist x).2 h).of_isotopic (IsotopicB.id_comp _).symm⟩

/-- In the example every endomorphism is a scalar, and the two forms of the invariant have the
same values: a value at the colour of some degree `v` with the scalar `(-1)^v`, and a value for
the trace `f ↦ (-1)^x · scalar f` on all objects. -/
theorem exists_isRenormalizedValueAt_iff_signTwist
    (L : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ZMod 5) :
    (∃ v : ZMod 4, IsRenormalizedValueAt signTwist (ob v) (sign v) L x) ↔
      IsRenormalizedValue signTwist ⊤ dimFamily L x := by
  constructor
  · rintro ⟨v, h⟩
    exact isRenormalizedValue_of_isRenormalizedValueAt ModifiedTrace.isRightTrace_dimFamily
      trivial (mul_one (sign v)) h
  · rintro ⟨-, V, hV, T, hT, rfl⟩
    exact ⟨V.deg, isRibbon_signTwist, ModifiedTrace.isSimple_pointed _, T, scalar (eval signTwist T), hT, eq_scalar_smul_id _,
      rfl⟩

/-- In the example, at the colour of degree `1` with any scalar `d`, the unknot coloured by the
object of degree `1` has exactly one value, the scalar `d` itself: for `d = 2` it is `2`, and
not `3`, the inverse of `2`. -/
theorem isRenormalizedValueAt_unknot_signTwist (d x : ZMod 5) :
    IsRenormalizedValueAt signTwist (ob 1) d
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true)))) x ↔ x = d := by
  constructor
  · rintro ⟨hθ, hs, T, c, hT, hc, rfl⟩
    have h := (isRenormalizedValue_unknot_signTwist (sign 1 * c)).1
      (isRenormalizedValue_of_isRenormalizedValueAt ModifiedTrace.isRightTrace_dimFamily trivial
        (mul_one (sign 1)) ⟨hθ, hs, T, c, hT, hc, rfl⟩)
    have h1 : ∀ a : ZMod 5, sign 1 * a = 4 → a = 1 := by decide
    rw [h1 c h, mul_one]
  · rintro rfl
    exact isRenormalizedValueAt_unknot isRibbon_signTwist (ModifiedTrace.isSimple_pointed _) x

/-- In the example, at the colour of degree `1` with any scalar `d`, the unknot with a positive
full twist coloured by the object of degree `1` has exactly one value, `d · 3`: the scalar `d`
times the value `3` of the twist. -/
theorem isRenormalizedValueAt_closure_twist_signTwist (d x : ZMod 5) :
    IsRenormalizedValueAt signTwist (ob 1) d
      (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true)))) x ↔ x = d * 3 := by
  constructor
  · rintro ⟨hθ, hs, T, c, hT, hc, rfl⟩
    have h := (isRenormalizedValue_closure_twist_signTwist (sign 1 * c)).1
      (isRenormalizedValue_of_isRenormalizedValueAt ModifiedTrace.isRightTrace_dimFamily trivial
        (mul_one (sign 1)) ⟨hθ, hs, T, c, hT, hc, rfl⟩)
    have h1 : ∀ a : ZMod 5, sign 1 * a = 2 → a = 3 := by decide
    rw [h1 c h]
  · rintro rfl
    exact isRenormalizedValueAt_closure_twist isRibbon_signTwist (ob 1)
      (ModifiedTrace.isSimple_pointed _) d 3
      (Pointed.hom_ext (by decide))

/-- In the example, the unknot coloured by the object of degree `1` has no value at the colour
of degree `0`, whatever the scalar. -/
theorem not_isRenormalizedValueAt_unknot_signTwist (d x : ZMod 5) :
    ¬ IsRenormalizedValueAt signTwist (ob 0) d
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true)))) x :=
  not_isRenormalizedValueAt_unknot signTwist (ob 0) d (ob 1)
    (fun h => absurd (congrArg Pointed.deg h) (by decide)) x

/-- In the example the objects with the scalars `(-1)^v` form an ambidextrous family: the values
at any two of the colours agree on every closed diagram. -/
theorem eq_of_isRenormalizedValueAt_signTwist (v w : ZMod 4)
    {L : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x x' : ZMod 5} (h : IsRenormalizedValueAt signTwist (ob v) (sign v) L x)
    (h' : IsRenormalizedValueAt signTwist (ob w) (sign w) L x') : x = x' :=
  h.eq_of_isRightTrace ModifiedTrace.isRightTrace_dimFamily (hV := trivial) (hW := trivial)
    (mul_one (sign v)) (mul_one (sign w)) (IsotopicB.refl L) h'

/-- In vector spaces the line is a colour: its unknot has the value `d`. -/
theorem isRenormalizedValueAt_unknot_vec_unit (K : Type u) [Field K] (d : K) :
    IsRenormalizedValueAt (Iso.refl (𝟭 (FGModuleCat K))) (𝟙_ (FGModuleCat K)) d
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (𝟙_ (FGModuleCat K), true)))) d :=
  isRenormalizedValueAt_unknot (ModifiedTrace.fgModuleCat_isRibbon_refl K)
    (ModifiedTrace.isSimple_vec_unit K) d

/-- In vector spaces there is no value at the zero space, which is not simple. -/
theorem not_isRenormalizedValueAt_vec_zero (K : Type u) [Field K] (d : K)
    (L : RibbonDiagramB (FGModuleCat K) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : K) :
    ¬ IsRenormalizedValueAt (Iso.refl (𝟭 (FGModuleCat K))) (ModifiedTrace.zeroDim K) d L x :=
  fun h => ModifiedTrace.not_isSimple_vec_zero K h.2.1

/-- In vector spaces there is no value at the plane, although the open unknot evaluates to a
scalar: a graph with a coupon would have none. -/
theorem not_isRenormalizedValueAt_vec_two (K : Type u) [Field K] (d : K)
    (L : RibbonDiagramB (FGModuleCat K) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : K) :
    ¬ IsRenormalizedValueAt (Iso.refl (𝟭 (FGModuleCat K))) (ModifiedTrace.twoDim K) d L x :=
  fun h => ModifiedTrace.not_isSimple_vec_two K h.2.1

/-- In the example the family `f ↦ scalar f` is cyclic but is not a right trace for the sign
twist, and no closed diagram has a value with respect to it. -/
theorem not_isRenormalizedValue_plainFamily
    (L : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ZMod 5) : ¬ IsRenormalizedValue signTwist ⊤ plainFamily L x :=
  not_isRenormalizedValue_of_not_isRightTrace ModifiedTrace.not_isRightTrace_plainFamily L x

/-- In the example no closed diagram has a value for the skew twist, which is a twist and not a
ribbon structure, even with respect to the zero family. -/
theorem not_isRenormalizedValue_skewTwist
    (L : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ZMod 5) : ¬ IsRenormalizedValue skewTwist ⊤ 0 L x :=
  not_isRenormalizedValue_of_not_isRightTrace ModifiedTrace.not_isRightTrace_skewTwist L x

/-- In the example no closed diagram has a value at any colour, with any scalar, for the skew
twist, which is a twist and not a ribbon structure. -/
theorem not_isRenormalizedValueAt_skewTwist (V : Pointed b45) (d : ZMod 5)
    (L : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ZMod 5) : ¬ IsRenormalizedValueAt skewTwist V d L x :=
  fun h => not_isRibbon_skewTwist h.1

/-- In the example, for the class of the objects of degree `0`, which is not an ideal, the
unknot coloured by the object of degree `1` has no value, whatever the linear forms. -/
theorem not_isRenormalizedValue_unknot_degZeroClass
    (t : ∀ P : degZeroClass.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ZMod 5] ZMod 5) (x : ZMod 5) :
    ¬ IsRenormalizedValue signTwist degZeroClass t
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true)))) x :=
  not_isRenormalizedValue_unknot signTwist degZeroClass t (ob 1)
    (show ¬ (1 : ZMod 4) = 0 by decide) x

end Numbers

/-! ### Ribbon graphs of the cube -/

section Cube

open QuantumGroup UnrolledSl2

/-- The link with `CGP.IsRenormalizedValue`, the invariant `F'` of the closed ribbon graphs of
the cube coloured by weight modules of the unrolled quantum group of `sl(2)`: a value of the
renormalised invariant of the modified trace on a diagram in elementary graphs is a value of
`F'` on every ribbon graph of the cube that the diagram draws. -/
theorem isRenormalizedValue_cube {r : ℕ} [NeZero r] (hr : 2 ≤ r) {Λ : CGP.ClosedDiagram r}
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hΛ : Λ.figure = E.figure)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : CGP.IsModifiedTrace r t) {x : ℂ}
    (hx : IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t E x) :
    CGP.IsRenormalizedValue r Λ x :=
  (CGP.isRenormalizedValue_iff_deformable hr _).2 ⟨t, ht, E, Λ, hΛ, Relation.EqvGen.refl _, hx⟩

/-- The sources' case.  For the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` there is a
modified trace on the projective weight modules, and with respect to it the unknot coloured by
the module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has the value `d(α)`, the modified dimension. -/
theorem exists_isRenormalizedValue_unknot_typicalModule (r : ℕ) [NeZero r] :
    ∃ t, CGP.IsModifiedTrace r t ∧ ∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t
        (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))))
        (CGP.modifiedDim r α) := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  refine ⟨t, ht, fun α hα => ?_⟩
  have h := isRenormalizedValue_unknot ht.1
    ⟨typicalModule r α, WeightModuleB.projective_typicalModule hα⟩
  rwa [ht.2 α _ hα] at h

/-- The sources' invariant.  For the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` there is
exactly one modified trace `t` on the projective weight modules.  With respect to it a closed graph
`L` has a value if and only if one of its edges is coloured by a projective module, and the value is
`t_P (F(T))` whenever cutting an edge coloured by a projective module `P` leaves the graph `T`. -/
theorem exists_modifiedTrace_isRenormalizedValue_iff (r : ℕ) [NeZero r] :
    ∃ t, (∀ t', CGP.IsModifiedTrace r t' ↔ t' = t) ∧
      ∀ L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
        ((∃ x, IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t L x) ↔
          HasAdm (isProjective (WeightModuleB r)) L) ∧
        ∀ (P : (isProjective (WeightModuleB r)).FullSubcategory)
          (T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P.obj, true))
            (FreeMonoidalCategory.of (P.obj, true))), IsotopicB (closure T) L → ∀ x,
          (IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t L x ↔
            x = t P (eval (WeightModuleB.twist r) T)) := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  refine ⟨t, fun t' => ⟨fun h => h.eq ht, fun h => h ▸ ht⟩, fun L => ⟨?_, fun P T hT x => ?_⟩⟩
  · rw [← existsUnique_isRenormalizedValue_iff_hasAdm ht.1]
    refine ⟨fun ⟨x, hx⟩ => ?_, ExistsUnique.exists⟩
    obtain ⟨V, hV, T, hT, rfl⟩ := hx.2
    exact ⟨_, hx, fun y hy =>
      (isRenormalizedValue_closure_iff ht.1 ⟨V, hV⟩ T y).1 (hy.of_isotopic hT.symm)⟩
  · rw [← isRenormalizedValue_closure_iff ht.1 P T]
    exact ⟨fun h => h.of_isotopic hT.symm, fun h => h.of_isotopic hT⟩

/-- The sources' case at a colour.  For the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`
the unknot coloured by the module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has exactly one value at the
colour `V_α` with the scalar `d(α)`: the modified dimension `d(α)`. -/
theorem isRenormalizedValueAt_unknot_typicalModule_iff (r : ℕ) [NeZero r] {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (CGP.modifiedDim r α)
        (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = CGP.modifiedDim r α := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hP : isProjective (WeightModuleB r) (typicalModule r α) :=
    WeightModuleB.projective_typicalModule hα
  constructor
  · intro h
    exact ((isRenormalizedValue_closure_iff ht.1 ⟨typicalModule r α, hP⟩ (RibbonDiagramB.id _)
      x).1 (isRenormalizedValue_of_isRenormalizedValueAt ht.1 hP (ht.2 α hP hα) h)).trans
      (ht.2 α hP hα)
  · rintro rfl
    exact isRenormalizedValueAt_unknot ht.1.1 (typicalModule_smul_id_bijective (NeZero.pos r) α) _

/-- The sources' case at a colour.  For the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`
the Hopf link with linking number `1` and framings `0` whose components are coloured by the
modules `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, and `V_β` has exactly one value at the colour `V_α` with
the scalar `d(α)`: the number `(-1) ^ (r - 1) r q ^ (α β)`, symmetric in `α` and `β`. -/
theorem isRenormalizedValueAt_hopf_typicalModule_iff (r : ℕ) [NeZero r] {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (β x : ℂ) :
    IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (CGP.modifiedDim r α)
        (Links.hopf (typicalModule r α) (typicalModule r β)) x ↔
      x = (-1) ^ (r - 1) * r * CGP.qPow r (α * β) := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hP : isProjective (WeightModuleB r) (typicalModule r α) :=
    WeightModuleB.projective_typicalModule hα
  have hw := WeightModuleB.isRenormalizedValueAt_hopf_typicalModule hα β
  have key : ∀ y : ℂ, IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
      (CGP.modifiedDim r α) (Links.hopf (typicalModule r α) (typicalModule r β)) y →
      y = t ⟨typicalModule r α, hP⟩ (eval (WeightModuleB.twist r) (Links.closeSecond
        ((RibbonDiagramB.crossing (Links.pos (typicalModule r α))
          (Links.pos (typicalModule r β))).comp
          (RibbonDiagramB.crossing (Links.pos (typicalModule r β))
            (Links.pos (typicalModule r α)))))) :=
    fun y h => (isRenormalizedValue_closure_iff ht.1 ⟨typicalModule r α, hP⟩ _ y).1
      (isRenormalizedValue_of_isRenormalizedValueAt ht.1 hP (ht.2 α hP hα) h)
  constructor
  · intro h
    exact (key x h).trans (key _ hw).symm
  · rintro rfl
    exact hw

/-- The sources' recovery of the coloured Jones invariant.  With all strands coloured `V_0` the
closure of a braid word on `m + 1` strands has at this colour exactly one value: the sign
`(-1) ^ ((r - 1) (m + 1))` times the value at `T = exp (-π i / (2 r))` of the coloured Jones
polynomial of the word for the colour `r` without its writhe factor. -/
theorem isRenormalizedValueAt_braidClosure_typicalModule_zero_iff (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (x : ℂ) :
    IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r 0) (CGP.modifiedDim r 0)
        (braidClosure (typicalModule r 0) w) x ↔
      x = (-1) ^ ((r - 1) * (m + 1)) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / (2 * r))) (Complex.exp_ne_zero _))
          (LaurentPolynomial.T (-(((r : ℤ) ^ 2 - 1) * ColoredJones.wordExponent w)) *
            ColoredJones.normalized r (m + 1) w) := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hα : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
  have hP : isProjective (WeightModuleB r) (typicalModule r 0) :=
    WeightModuleB.projective_typicalModule hα
  have hw := WeightModuleB.isRenormalizedValueAt_braidClosure_typicalModule_zero_of_even
    (Units.mk0 (Complex.exp (-(Real.pi * Complex.I) / (2 * r))) (Complex.exp_ne_zero _)) rfl hr w
    (n := m + 1) ⟨m + 1, rfl⟩ _ (IsotopicB.refl (braidClosure (typicalModule r 0) w))
  refine ⟨fun h => h.eq_of_isRightTrace ht.1 hP hP (ht.2 0 hP hα) (ht.2 0 hP hα)
    (IsotopicB.refl _) hw, ?_⟩
  rintro rfl
  exact hw

end Cube

end RibbonDiagramB
