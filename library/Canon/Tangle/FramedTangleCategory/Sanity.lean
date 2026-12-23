/-
Tests of `Canon.Tangle.FramedTangleCategory`: the category of the bundle is the category
`TangleB.FT` of framed tangles; its objects are the sign words, the tensor product of words is
their concatenation, the unit is the empty word, and every object is a tensor product of copies of
the generating object and of its dual; the morphisms are the isotopy classes of framed tangles,
the identities are the classes of vertical strands, a composite has the second tangle on top of
the first and a tensor product has the first tangle on the left of the second and is the only
class made so; the strand of the generating object is directed upwards and the strand of its dual
is directed downwards; the braiding of the generating object with itself is the class of the
crossing in which the strand from the bottom left passes in front, and it is not its own inverse;
the pairing of the generating object with its dual has the classes of a cup and of a cap as
coevaluation and evaluation; there is no morphism from the generating object to the unit and the
generating object is not its dual; the twist is the twist of the category of framed tangles, its
component at the dual of the generating object is the class of the straight ribbon with one full
turn, which is not the identity and not an involution, it is balanced with the braiding, and the
identity is not.
-/
import Canon.Tangle.FramedTangleCategory
import Canon.Tangle.FramedRibbon.Sanity
import Canon.Tangle.FramedCategory.Sanity
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.WordExamples

namespace TangleB.FramedTangleCategorySanity

open CategoryTheory MonoidalCategory

/-- The monoidal structure of the bundle. -/
@[reducible]
noncomputable def monoidal : MonoidalCategory framedTangleCategory.1 :=
  framedTangleCategory.2.1

attribute [local instance] monoidal

/-- The braiding of the bundle. -/
@[reducible]
noncomputable def braided : BraidedCategory framedTangleCategory.1 :=
  framedTangleCategory.2.2.1

attribute [local instance] braided

/-- The generating object of the bundle. -/
noncomputable def gen : framedTangleCategory.1 :=
  framedTangleCategory.2.2.2.1

/-- The dual of the generating object of the bundle. -/
noncomputable def dualGen : framedTangleCategory.1 :=
  framedTangleCategory.2.2.2.2.1

/-- The pairing of the generating object of the bundle with its dual. -/
@[instance_reducible]
noncomputable def genPairing : ExactPairing gen dualGen :=
  framedTangleCategory.2.2.2.2.2.1

/-- The twist of the bundle. -/
noncomputable def twistIso : 𝟭 framedTangleCategory.1 ≅ 𝟭 framedTangleCategory.1 :=
  framedTangleCategory.2.2.2.2.2.2

/-- A sign word as an object of the category of the bundle. -/
def ofWord (v : List Bool) : framedTangleCategory.1 :=
  FT.of v

/-- The tensor product of the generating objects and the duals named by a list: `false` stands
for the generating object and `true` for its dual. -/
noncomputable def tensorList : List Bool → framedTangleCategory.1
  | [] => 𝟙_ framedTangleCategory.1
  | s :: l => (if s then dualGen else gen) ⊗ tensorList l

/-! ### The category, its objects and its tensor product -/

/-- The category of the bundle is the category of framed tangles. -/
theorem fst_eq : framedTangleCategory.1 = FT :=
  rfl

/-- The monoidal structure, the braiding and the twist of the bundle are those of the category
of framed tangles. -/
theorem monoidal_eq_and_braided_eq_and_twist_eq :
    framedTangleCategory.2.1 = FT.monoidalCategory ∧
      framedTangleCategory.2.2.1 = FT.braidedCategory ∧
      framedTangleCategory.2.2.2.2.2.2 = FT.twist :=
  ⟨rfl, rfl, rfl⟩

/-- The tensor product of two words is their concatenation: the first word is on the left. -/
theorem tensorObj_eq (v w : List Bool) : ofWord v ⊗ ofWord w = ofWord (v ++ w) :=
  rfl

/-- The unit object is the empty word. -/
theorem tensorUnit_eq : 𝟙_ framedTangleCategory.1 = ofWord [] :=
  rfl

/-- The generating object is a one-letter word and its dual is the other one-letter word. -/
theorem gen_eq_and_dualGen_eq : gen = ofWord [false] ∧ dualGen = ofWord [true] :=
  ⟨rfl, rfl⟩

/-- The generating object is not its dual. -/
theorem gen_ne_dualGen : gen ≠ dualGen := by
  intro h
  have h' : ([false] : List Bool) = [true] := h
  simp at h'

/-- The tensor product of generating objects and duals named by a list is the list itself as a
sign word. -/
theorem tensorList_eq : ∀ l : List Bool, tensorList l = ofWord l
  | [] => rfl
  | s :: l => by
    have h := tensorList_eq l
    cases s
    · exact congrArg (fun x : framedTangleCategory.1 => gen ⊗ x) h
    · exact congrArg (fun x : framedTangleCategory.1 => dualGen ⊗ x) h

/-- Every object is a tensor product of copies of the generating object and of its dual. -/
theorem exists_eq_tensorList (x : framedTangleCategory.1) : ∃ l : List Bool, x = tensorList l :=
  ⟨x, (tensorList_eq x).symm⟩

/-! ### The morphisms -/

/-- Every morphism from `v` to `w` is the class of a framed tangle with bottom word `v` and top
word `w`. -/
theorem exists_isClassOf {v w : List Bool} (f : ofWord v ⟶ ofWord w) :
    ∃ (a c : ℕ) (T : FramedTangleB a c),
      FramedHom.IsClassOf f T ∧ T.botWord = v ∧ T.topWord = w :=
  FramedCategorySanity.exists_isClassOf f

/-- Two morphisms with members that have the same numbers of components are equal exactly when
these members are isotopic with free ends: the morphisms are the isotopy classes. -/
theorem eq_iff_freeEndIsotopic {v w : List Bool} {f g : ofWord v ⟶ ofWord w} {a c : ℕ}
    {S T : FramedTangleB a c} (hf : FramedHom.IsClassOf f S) (hg : FramedHom.IsClassOf g T) :
    f = g ↔ S.FreeEndIsotopic T :=
  FramedCategorySanity.eq_iff_freeEndIsotopic hf hg

/-- The identity of a word is the class of the vertical strands on it. -/
theorem isClassOf_id (v : List Bool) :
    FramedHom.IsClassOf (𝟙 (ofWord v)) (FramedTangleB.strands v) :=
  FramedCategorySanity.isClassOf_id v

/-- The composite `f ≫ g` is the class of a member of `g` put on top of a member of `f`, whatever
the members: the second morphism is on top. -/
theorem isClassOf_comp {u v w : List Bool} {f : ofWord u ⟶ ofWord v} {g : ofWord v ⟶ ofWord w}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hS : FramedHom.IsClassOf f S) (hT : FramedHom.IsClassOf g T)
    (hU : T.IsProduct S U) : FramedHom.IsClassOf (f ≫ g) U :=
  FramedCategorySanity.isClassOf_comp hS hT hU

/-- The tensor product `f ⊗ₘ g` is the class of a member of `f` with a member of `g` placed to
its right, whatever the members: the first morphism is on the left. -/
theorem isClassOf_tensorHom {u v w z : List Bool} {f : ofWord u ⟶ ofWord v}
    {g : ofWord w ⟶ ofWord z} {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁}
    {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c} (hS : FramedHom.IsClassOf f S)
    (hT : FramedHom.IsClassOf g T) (hU : S.IsTensor T U) : FramedHom.IsClassOf (f ⊗ₘ g) U :=
  FramedRibbonSanity.isClassOf_tensorHom hS hT hU

/-- The tensor product of two morphisms is the only class that is made of a member of the first
with a member of the second placed to its right: the class chosen in the definition of the
tensor product exists and no other class could be chosen. -/
theorem isTensor_iff_eq_tensorHom {u v w z : List Bool} (f : ofWord u ⟶ ofWord v)
    (g : ofWord w ⟶ ofWord z) (h : ofWord (u ++ w) ⟶ ofWord (v ++ z)) :
    FramedHom.IsTensor f g h ↔ h = f ⊗ₘ g :=
  FramedRibbonSanity.isTensor_iff_eq_tensorHom f g h

/-- There is no morphism from the generating object to the unit object: a framed tangle has an
even number of end points. -/
theorem isEmpty_hom_gen_unit : IsEmpty (gen ⟶ 𝟙_ framedTangleCategory.1) :=
  FramedCategorySanity.isEmpty_hom_of_odd (v := FT.of [false]) (w := FT.of []) (by decide)

/-! ### The directions of the strands -/

/-- A framed tangle with one letter on its bottom line and one letter on its top line has one
arc; if both letters are `s`, the arc leaves the bottom face and arrives on the top face when
`s = false`, and it leaves the top face and arrives on the bottom face when `s = true`. -/
theorem arc_of_hasEnds_singleton {s : Bool} {a c : ℕ} {T : FramedTangleB a c}
    (h : T.HasEnds [s] [s]) :
    ∃ i : Fin a, (T.arc i (if s then 1 else 0)).2.2 = 0 ∧
      (T.arc i (if s then 0 else 1)).2.2 = T.height := by
  classical
  have ha : a = 1 := by
    have := T.toTangleB.length_topWord_add_length_botWord
    rw [h.1, h.2] at this
    simp at this
    omega
  subst ha
  obtain ⟨L, hmem, hs⟩ := T.toTangleB.exists_list_faceWord false
  obtain ⟨L', hmem', hs'⟩ := T.toTangleB.exists_list_faceWord true
  have hb : L.map T.toTangleB.endSign = [s] :=
    (T.toTangleB.faceWord_eq_map false hmem hs).symm.trans h.1
  have ht : L'.map T.toTangleB.endSign = [s] :=
    (T.toTangleB.faceWord_eq_map true hmem' hs').symm.trans h.2
  obtain ⟨e, rfl, he⟩ : ∃ e, L = [e] ∧ T.toTangleB.endSign e = s := by
    match L, hb with
    | [e], hb => exact ⟨e, rfl, by simpa using hb⟩
  obtain ⟨e', rfl, he'⟩ : ∃ e', L' = [e'] ∧ T.toTangleB.endSign e' = s := by
    match L', ht with
    | [e'], ht => exact ⟨e', rfl, by simpa using ht⟩
  have hbot : ¬ T.toTangleB.IsTopEnd e := by
    have := (hmem e).1 (by simp)
    simpa using this
  have htop : T.toTangleB.IsTopEnd e' := by
    have := (hmem' e').1 (by simp)
    simpa using this
  have h0 : (T.toTangleB.endPoint e).2.2 = 0 := (T.toTangleB.not_isTopEnd_iff e).1 hbot
  have e2 : e.2 = s := by
    have := he
    simp only [TangleB.endSign, hbot, decide_false, Bool.xor_false] at this
    exact this
  have e2' : e'.2 = !s := by
    have := he'
    simp only [TangleB.endSign, htop, decide_true, Bool.xor_true] at this
    cases hx : e'.2 <;> simp_all
  refine ⟨0, ?_, ?_⟩
  · have : e = (0, s) := Prod.ext (Subsingleton.elim _ _) e2
    rw [this] at h0
    exact h0
  · have : e' = (0, !s) := Prod.ext (Subsingleton.elim _ _) e2'
    rw [this] at htop
    have h1 : (T.toTangleB.endPoint (0, !s)).2.2 = T.height := htop
    cases s <;> exact h1

/-- The strand of the generating object is directed upwards: every member of the identity of
the fourth component of the bundle has one arc, which leaves the bottom face and arrives on the
top face. -/
theorem arc_of_isClassOf_id_generator :
    ∀ {a c : ℕ} {T : FramedTangleB a c},
      FramedHom.IsClassOf (𝟙 framedTangleCategory.2.2.2.1) T →
      ∃ i : Fin a, (T.arc i 0).2.2 = 0 ∧ (T.arc i 1).2.2 = T.height := by
  intro a c T h
  obtain ⟨i, h0, h1⟩ := arc_of_hasEnds_singleton (s := false) h.1
  exact ⟨i, by simpa using h0, by simpa using h1⟩

/-- The strand of the dual of the generating object is directed downwards: every member of its
identity has one arc, which leaves the top face and arrives on the bottom face. -/
theorem arc_of_isClassOf_id_dualGen {a c : ℕ} {T : FramedTangleB a c}
    (h : FramedHom.IsClassOf (𝟙 dualGen) T) :
    ∃ i : Fin a, (T.arc i 0).2.2 = T.height ∧ (T.arc i 1).2.2 = 0 := by
  obtain ⟨i, h0, h1⟩ := arc_of_hasEnds_singleton (s := true) h.1
  exact ⟨i, by simpa using h1, by simpa using h0⟩

/-! ### The braiding -/

/-- The braiding of the generating object with itself is the class of the crossing of two
strands directed upwards in which the strand from the bottom left passes in front: here the
braiding is the third component of the bundle, for its second component, and the generating
object is the fourth. -/
theorem isClassOf_braiding_generator :
    FramedHom.IsClassOf
      (@BraidedCategory.braiding framedTangleCategory.1 _ framedTangleCategory.2.1
        framedTangleCategory.2.2.1 framedTangleCategory.2.2.2.1 framedTangleCategory.2.2.2.1).hom
      (FramedTangleB.crossing true true true) :=
  FramedRibbonSanity.isClassOf_braiding_hom false false

/-- The same with the names of this file. -/
theorem isClassOf_braiding_gen :
    FramedHom.IsClassOf (β_ gen gen).hom (FramedTangleB.crossing true true true) :=
  isClassOf_braiding_generator

/-- The inverse of the braiding of the generating object with itself is the class of the
crossing in which the strand from the bottom left passes behind. -/
theorem isClassOf_braiding_gen_inv :
    FramedHom.IsClassOf (β_ gen gen).inv (FramedTangleB.crossing false true true) :=
  FramedRibbonSanity.isClassOf_braiding_inv false false

/-- The braiding of the generating object with itself is not its own inverse: the category of
framed tangles is not symmetric. -/
theorem braiding_gen_hom_ne_inv : (β_ gen gen).hom ≠ (β_ gen gen).inv :=
  FramedRibbonSanity.braiding_hom_ne_inv false

/-! ### The dual of the generating object -/

/-- The coevaluation of the pairing of the generating object with its dual is the class of a
cup, and its evaluation is the class of a cap. -/
theorem isClassOf_coevaluation_and_evaluation :
    FramedHom.IsClassOf (@ExactPairing.coevaluation _ _ _ gen dualGen genPairing)
        (FramedTangleB.cup false) ∧
      FramedHom.IsClassOf (@ExactPairing.evaluation _ _ _ gen dualGen genPairing)
        (FramedTangleB.cap false) :=
  ⟨FramedHom.isClassOf_mk _ _, FramedHom.isClassOf_mk _ _⟩

/-! ### The twist -/

/-- The component of the twist at the dual of the generating object, the strand directed
downwards, is the class of the straight ribbon with one full turn: here the twist is the last
component of the bundle and the dual of the generating object is the fifth. -/
theorem isClassOf_twist_app_dualGenerator :
    FramedHom.IsClassOf
      (framedTangleCategory.2.2.2.2.2.2.hom.app framedTangleCategory.2.2.2.2.1)
      FramedTangleB.fullTwist :=
  FramedRibbonSanity.isClassOf_twist_app_generator

/-- The same with the names of this file. -/
theorem isClassOf_twistIso_app_dualGen :
    FramedHom.IsClassOf (twistIso.hom.app dualGen) FramedTangleB.fullTwist :=
  isClassOf_twist_app_dualGenerator

/-- The twist of the dual of the generating object is not the identity: the framing of a ribbon
is part of a morphism. -/
theorem twistIso_app_dualGen_ne_id : twistIso.hom.app dualGen ≠ 𝟙 dualGen :=
  FramedRibbonSanity.twist_app_generator_ne_id

/-- Two full turns do not cancel: the twist of the dual of the generating object followed by
itself is not the identity, so the turns of the framing are counted in the integers. -/
theorem twistIso_app_dualGen_comp_self_ne_id :
    twistIso.hom.app dualGen ≫ twistIso.hom.app dualGen ≠ 𝟙 dualGen :=
  FramedRibbonSanity.twist_app_generator_comp_self_ne_id

/-- The twist is balanced with the braiding: the twist of a tensor product is the double
braiding followed by the twists of the two factors. -/
theorem twistIso_app_tensor (x y : framedTangleCategory.1) :
    twistIso.hom.app (x ⊗ y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ (twistIso.hom.app x ⊗ₘ twistIso.hom.app y) :=
  FramedRibbonSanity.twist_app_tensor x y

/-- The identity is not balanced with the braiding, so the balancing law says something of the
twist. -/
theorem not_isTwist_refl : ¬ TensorCat.IsTwist (Iso.refl (𝟭 framedTangleCategory.1)) :=
  FramedRibbonSanity.not_isTwist_refl

/-! ### Links, framings and the end vector of the entry -/

/-- The round circle is an endomorphism of the unit object other than the identity: closed
ribbons are part of the morphisms. -/
theorem exists_isClassOf_ring_ne_id :
    ∃ f : 𝟙_ framedTangleCategory.1 ⟶ 𝟙_ framedTangleCategory.1,
      FramedHom.IsClassOf f FramedTangleB.ring ∧ f ≠ 𝟙 _ := by
  obtain ⟨v, f, hv, hf, hne⟩ := FramedCategorySanity.exists_isClassOf_ring_ne_id
  obtain rfl : v = ([] : List Bool) := List.length_eq_zero_iff.1 hv
  exact ⟨f, hf, hne⟩

/-- The full turns of a ribbon are counted by the integers: the strands with `m` and with `n`
full turns give the same endomorphism of the dual of the generating object exactly when
`m = n`. -/
theorem eq_iff_of_isClassOf_twist {m n : ℤ} {f g : dualGen ⟶ dualGen}
    (hf : FramedHom.IsClassOf f (FramedTangleB.twist m))
    (hg : FramedHom.IsClassOf g (FramedTangleB.twist n)) : f = g ↔ m = n :=
  FramedCategorySanity.eq_iff_of_isClassOf_twist hf hg

/-- The morphisms from `v` to `w` are the framed oriented tangles of the entry, with the end
vector `(1, 0, 0)`: every morphism is the class of the quarter turns of such a framing. -/
theorem exists_isFraming_isClassOf {v w : List Bool} (f : ofWord v ⟶ ofWord w) :
    ∃ (a c : ℕ) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
      (G : FramedTangleB a c), T.IsFraming (1, 0, 0) ν μ ∧ T.HasTransversalEnds ∧
        T.botWord = v ∧ T.topWord = w ∧ G.IsQuarterTurnOf T ν μ ∧ FramedHom.IsClassOf f G :=
  FramedCategorySanity.exists_isClassOf_isQuarterTurnOf (v := FT.of v) (w := FT.of w) f

/-- Such a framing of a tangle from `v` to `w` gives exactly one morphism from `v` to `w`. -/
theorem existsUnique_isClassOf_isQuarterTurnOf {v w : List Bool} {a c : ℕ} {T : TangleB a c}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hT : T.IsFraming (1, 0, 0) ν μ)
    (ht : T.HasTransversalEnds) (hv : T.botWord = v) (hw : T.topWord = w) :
    ∃! f : ofWord v ⟶ ofWord w,
      ∃ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ ∧ FramedHom.IsClassOf f G :=
  FramedCategorySanity.existsUnique_isClassOf_isQuarterTurnOf (v := FT.of v) (w := FT.of w)
    hT ht hv hw

/-- Every morphism is built from identities, crossings, cups and caps by composition and by
placing side by side. -/
theorem hom_induction (P : ∀ {v w : framedTangleCategory.1}, (v ⟶ w) → Prop)
    (hid : ∀ v : framedTangleCategory.1, P (𝟙 v))
    (hcrossing : ∀ (p up₀ up₁ : Bool) {v w : framedTangleCategory.1} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.crossing p up₀ up₁) → P f)
    (hcup : ∀ (s : Bool) {v w : framedTangleCategory.1} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.cup s) → P f)
    (hcap : ∀ (s : Bool) {v w : framedTangleCategory.1} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.cap s) → P f)
    (hcomp : ∀ {u v w : framedTangleCategory.1} (f : u ⟶ v) (g : v ⟶ w), P f → P g → P (f ≫ g))
    (htensor : ∀ {u v w z x y : framedTangleCategory.1} (f : u ⟶ v) (g : w ⟶ z) (h : x ⟶ y),
      FramedHom.IsTensor f g h → P f → P g → P h)
    {v w : framedTangleCategory.1} (f : v ⟶ w) : P f :=
  FramedCategorySanity.hom_induction P hid hcrossing hcup hcap hcomp htensor f

/-- The bundle, with the duals of `TangleB.FT.rigidCategory`, has the property that specifies
the category of framed tangles up to a bijection on morphisms. -/
theorem isFramedTangleCategory :
    @IsFramedTangleCategory (inferInstance : Category FT) monoidal braided
      (inferInstance : RightRigidCategory FT) twistIso :=
  FramedRibbonSanity.isFramedTangleCategory_twist


end TangleB.FramedTangleCategorySanity
