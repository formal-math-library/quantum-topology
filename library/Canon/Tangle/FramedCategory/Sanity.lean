/-
Tests of `Canon.Tangle.FramedCategory`: the morphisms of the category `TangleB.FT` are the
isotopy classes of the framed tangles between the two words, the identities are the classes of
the vertical strands (in coordinates, the strand of the letter `true` runs downwards and that of
`false` upwards, with the framing vector `(0, -1, 0)`), the composite is the class of the second
tangle put on top of the first and no other class, crossings are isomorphisms that are not
involutions, two crossings on three strands do not commute, the full turns of a strand are a
copy of the integers, there is no morphism between words with an odd number of letters
altogether, the round circle is an endomorphism of the empty word other than the identity,
every morphism is built from strands, crossings, cups and caps, the crossings, the cups, the
caps and the strands with full turns are members of morphisms between the words that they
join, the endomorphisms of the empty word are the classes of the framed links, a morphism forgets the
box and the positions of the end points, and it remembers every turn of the framing of a closed
component, every circle and the linking of two strands.
-/
import Canon.Tangle.FramedCategory
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.Ribbon.Generation
import Canon.Lemmas.Tangle.ProductWords
import Canon.Models.EndFraming.Classes
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Tangle.FramedIsotopy.Sanity
import Canon.Tangle.Isotopy.Sanity

namespace TangleB.FramedCategorySanity

open CategoryTheory

/-! ### The morphisms are the isotopy classes of the framed tangles between the two words -/

/-- The members of a morphism from `v` to `w` go from `v` to `w`: the source is the word on the
bottom line and the target is the word on the top line. -/
theorem words_of_isClassOf {v w : FT} {f : v ⟶ w} {a c : ℕ} {T : FramedTangleB a c}
    (h : FramedHom.IsClassOf f T) : T.botWord = v ∧ T.topWord = w := by
  obtain ⟨h, -⟩ := h
  exact h

/-- Every morphism from `v` to `w` is the class of a framed tangle with bottom word `v` and top
word `w`. -/
theorem exists_isClassOf {v w : FT} (f : v ⟶ w) :
    ∃ (a c : ℕ) (T : FramedTangleB a c),
      FramedHom.IsClassOf f T ∧ T.botWord = v ∧ T.topWord = w := by
  obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf f
  exact ⟨a, c, T, hT, hT.1⟩

/-- A framed tangle with bottom word `v` and top word `w` is a member of exactly one morphism
from `v` to `w`. -/
theorem existsUnique_isClassOf {a c : ℕ} (T : FramedTangleB a c) {v w : FT}
    (h : T.HasEnds v w) : ∃! f : v ⟶ w, FramedHom.IsClassOf f T :=
  ⟨FramedHom.mk T h, FramedHom.isClassOf_mk T h, fun _ hg => hg.eq (FramedHom.isClassOf_mk T h)⟩

/-- Two morphisms with members that have the same numbers of components are equal exactly when
these members are isotopic with free ends: the morphisms are the isotopy classes. -/
theorem eq_iff_freeEndIsotopic {v w : FT} {f g : v ⟶ w} {a c : ℕ} {S T : FramedTangleB a c}
    (hf : FramedHom.IsClassOf f S) (hg : FramedHom.IsClassOf g T) :
    f = g ↔ S.FreeEndIsotopic T := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact FramedHom.mk_eq_mk_iff h h'

/-- A member of a morphism from `v` to `w` has half as many arcs as the two words have letters
altogether, whatever the member: every arc has two ends. -/
theorem two_mul_arcs_of_isClassOf {v w : FT} {f : v ⟶ w} {a c : ℕ} {T : FramedTangleB a c}
    (h : FramedHom.IsClassOf f T) : 2 * a = List.length v + List.length w := by
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h
  have := T.length_topWord_add_length_botWord
  omega

/-- There is no morphism between two words that have an odd number of letters altogether, for
instance from a one-letter word to the empty word. -/
theorem isEmpty_hom_of_odd {v w : FT} (h : Odd (List.length v + List.length w)) :
    IsEmpty (v ⟶ w) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, c, T, hT, -⟩ := exists_isClassOf f
  have h' := two_mul_arcs_of_isClassOf hT
  rw [← h'] at h
  exact (Nat.not_odd_iff_even.2 (even_two_mul a)) h

/-! ### The identities -/

/-- The identity of a word is the class of the vertical strands on it. -/
theorem isClassOf_id (v : FT) : FramedHom.IsClassOf (𝟙 v) (FramedTangleB.strands v) :=
  FramedHom.isClassOf_mk _ _

/-- The letter `true` is a strand directed downwards, Le and Murakami's sign `+`. The identity of
the one-letter word `[true]` has a member with one arc, the vertical segment over the point
`(1/2, 0)` run from the top line to the bottom line, `t ↦ (1/2, 0, 1 - t)`, and with the framing
vector `(0, -1, 0)` all along it. -/
theorem id_true_strand_runs_downwards_frame_neg_y :
    ∃ T : FramedTangleB 1 0, FramedHom.IsClassOf (CategoryStruct.id (obj := FT) [true]) T ∧
      (∀ t : ℝ, T.arc 0 t = ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) ∧
      ∀ t : ℝ, T.arcFrame 0 t = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  refine ⟨FramedTangleB.strands [true], isClassOf_id _, fun t => ?_, fun t => rfl⟩
  change TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
  simp [TangleB.Curve.strand]

/-- The letter `false` is a strand directed upwards, Le and Murakami's sign `-`. The identity of
the one-letter word `[false]` has a member with one arc, the vertical segment over the point
`(1/2, 0)` run from the bottom line to the top line, `t ↦ (1/2, 0, t)`, and with the framing
vector `(0, -1, 0)` all along it. -/
theorem id_false_strand_runs_upwards_frame_neg_y :
    ∃ T : FramedTangleB 1 0, FramedHom.IsClassOf (CategoryStruct.id (obj := FT) [false]) T ∧
      (∀ t : ℝ, T.arc 0 t = ((1 / 2 : ℝ), (0 : ℝ), t)) ∧
      ∀ t : ℝ, T.arcFrame 0 t = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  refine ⟨FramedTangleB.strands [false], isClassOf_id _, fun t => ?_, fun t => rfl⟩
  change TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 false t = _
  simp [TangleB.Curve.strand]

/-! ### The composition -/

/-- Two composable morphisms have members of which the second can be put on top of the
first. -/
theorem exists_isProduct {u v w : FT} (f : u ⟶ v) (g : v ⟶ w) :
    ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁) (T : FramedTangleB a₂ c₂)
      (U : FramedTangleB a c),
      FramedHom.IsClassOf f S ∧ FramedHom.IsClassOf g T ∧ T.IsProduct S U := by
  obtain ⟨h, a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, -, hU⟩ := FramedHom.exists_isComp f g
  exact ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU⟩

/-- The composite `f ≫ g` is the class of a member of `g` put on top of a member of `f`,
whatever the members: the second morphism is on top. -/
theorem isClassOf_comp {u v w : FT} {f : u ⟶ v} {g : v ⟶ w} {a₁ c₁ a₂ c₂ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FramedHom.IsClassOf f S) (hT : FramedHom.IsClassOf g T) (hU : T.IsProduct S U) :
    FramedHom.IsClassOf (f ≫ g) U := by
  have hU' : U.HasEnds u w := ⟨hU.1.botWord_eq.trans hS.1.1, hU.1.topWord_eq.trans hT.1.2⟩
  exact ⟨hU', ((FramedHom.isComp_iff f g (FramedHom.mk U hU')).1
    ⟨_, _, _, _, _, _, S, T, U, hS, hT, FramedHom.isClassOf_mk U hU', hU⟩).symm⟩

/-- The composite `f ≫ g` is the only class that is a composite of `f` and `g`: the class chosen
in the definition of the composition is the only one that could be chosen. -/
theorem isComp_iff {u v w : FT} (f : u ⟶ v) (g : v ⟶ w) (h : u ⟶ w) :
    FramedHom.IsComp f g h ↔ h = f ≫ g :=
  FramedHom.isComp_iff f g h

/-! ### Crossings -/

/-- The class of a crossing followed by the class of the opposite crossing is an identity: the
classes of the crossings are isomorphisms. -/
theorem comp_eq_id_of_isClassOf_crossing (p s t : Bool) {v w : FT} {f : v ⟶ w} {g : w ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.crossing p (!s) (!t)))
    (hg : FramedHom.IsClassOf g (FramedTangleB.crossing (!p) (!t) (!s))) : f ≫ g = 𝟙 v := by
  obtain rfl : v = [s, t] :=
    hf.1.1.symm.trans ((TangleB.crossing_botWord p (!s) (!t)).trans (by simp))
  obtain rfl : w = [t, s] :=
    hf.1.2.symm.trans ((TangleB.crossing_topWord p (!s) (!t)).trans (by simp))
  obtain rfl : f = FramedHom.crossing p s t := hf.eq (FramedHom.isClassOf_mk _ _)
  obtain rfl : g = FramedHom.crossing (!p) t s := hg.eq (FramedHom.isClassOf_mk _ _)
  exact FramedHom.crossing_inv_of_isComp (fun f g h => (FramedHom.isComp_iff f g h).1) p s t

/-- The class of a crossing of two strands of the same sign is not an identity. -/
theorem ne_id_of_isClassOf_crossing (p s : Bool) {v : FT} {f : v ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.crossing p (!s) (!s))) : f ≠ 𝟙 v := by
  obtain rfl : v = [s, s] :=
    hf.1.1.symm.trans ((TangleB.crossing_botWord p (!s) (!s)).trans (by simp))
  obtain rfl : f = FramedHom.crossing p s s := hf.eq (FramedHom.isClassOf_mk _ _)
  exact FramedHom.crossing_ne_strands p s

/-- The two crossings of two strands have different classes: a strand does not pass through
another. -/
theorem ne_of_isClassOf_crossing (s t : Bool) {v w : FT} {f g : v ⟶ w}
    (hf : FramedHom.IsClassOf f (FramedTangleB.crossing true (!s) (!t)))
    (hg : FramedHom.IsClassOf g (FramedTangleB.crossing false (!s) (!t))) : f ≠ g := by
  obtain rfl : v = [s, t] :=
    hf.1.1.symm.trans ((TangleB.crossing_botWord true (!s) (!t)).trans (by simp))
  obtain rfl : w = [t, s] :=
    hf.1.2.symm.trans ((TangleB.crossing_topWord true (!s) (!t)).trans (by simp))
  obtain rfl : f = FramedHom.crossing true s t := hf.eq (FramedHom.isClassOf_mk _ _)
  obtain rfl : g = FramedHom.crossing false s t := hg.eq (FramedHom.isClassOf_mk _ _)
  exact FramedHom.crossing_true_ne_false s t

/-- The class of a crossing of two strands of the same sign followed by itself is not an
identity: the crossing is not an involution. -/
theorem comp_self_ne_id_of_isClassOf_crossing (s : Bool) {v : FT} {f : v ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.crossing true (!s) (!s))) : f ≫ f ≠ 𝟙 v := by
  obtain rfl : v = [s, s] :=
    hf.1.1.symm.trans ((TangleB.crossing_botWord true (!s) (!s)).trans (by simp))
  obtain rfl : f = FramedHom.crossing true s s := hf.eq (FramedHom.isClassOf_mk _ _)
  exact FramedHom.comp_crossing_crossing_ne_strands s

/-- Crossings of three strands do not commute. Let `b` be the class of the crossing of two
strands of the sign `s` in which the strand from the bottom left passes in front, and `i` the
class of one vertical strand; let `f` be a tensor product of `b` and `i` (the first two strands
cross) and `g` a tensor product of `i` and `b` (the last two strands cross). Then `f ≫ g` is not
`g ≫ f`. -/
theorem comp_ne_comp_of_isTensor (s : Bool) {x y v : FT} {b : x ⟶ x} {i : y ⟶ y}
    {f g : v ⟶ v} (hb : FramedHom.IsClassOf b (FramedTangleB.crossing true (!s) (!s)))
    (hi : FramedHom.IsClassOf i (FramedTangleB.strands [s])) (hf : FramedHom.IsTensor b i f)
    (hg : FramedHom.IsTensor i b g) : f ≫ g ≠ g ≫ f := by
  obtain rfl : x = [s, s] :=
    hb.1.1.symm.trans ((TangleB.crossing_botWord true (!s) (!s)).trans (by simp))
  obtain rfl : y = [s] := hi.1.1.symm.trans (TangleB.strands_botWord [s])
  obtain rfl : v = [s, s, s] := by
    obtain ⟨_, _, _, _, _, _, S, T, U, hS, hT, hU, hP⟩ := hf
    exact hU.1.1.symm.trans (hP.1.botWord_eq.trans (by rw [hS.1.1, hT.1.1]; rfl))
  obtain rfl : b = FramedHom.crossing true s s := hb.eq (FramedHom.isClassOf_mk _ _)
  obtain rfl : i = FramedHom.strands [s] := hi.eq (FramedHom.isClassOf_mk _ _)
  obtain rfl := (FramedHom.isTensor_iff (FramedHom.crossing true s s) (FramedHom.strands [s])
    f).1 hf
  obtain rfl := (FramedHom.isTensor_iff (FramedHom.strands [s]) (FramedHom.crossing true s s)
    g).1 hg
  exact FramedHom.comp_tensor_crossing_ne s

/-- The order of composition on three strands. With `f` and `g` as in the test above, a member
of `g` put on top of a member of `f`, which is a member of `f ≫ g`, is never a member of
`g ≫ f`. -/
theorem not_isClassOf_comp_of_isTensor (s : Bool) {x y v : FT} {b : x ⟶ x} {i : y ⟶ y}
    {f g : v ⟶ v} (hb : FramedHom.IsClassOf b (FramedTangleB.crossing true (!s) (!s)))
    (hi : FramedHom.IsClassOf i (FramedTangleB.strands [s])) (hf : FramedHom.IsTensor b i f)
    (hg : FramedHom.IsTensor i b g) {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁}
    {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c} (hS : FramedHom.IsClassOf f S)
    (hT : FramedHom.IsClassOf g T) (hU : T.IsProduct S U) :
    ¬ FramedHom.IsClassOf (g ≫ f) U := fun h =>
  comp_ne_comp_of_isTensor s hb hi hf hg ((isClassOf_comp hS hT hU).eq h)

/-! ### Full turns of the framing -/

/-- Turns of the framing add up under composition: the class of the strand with `n` full turns
followed by the class of the strand with `m` full turns is the class of the strand with `m + n`
full turns. -/
theorem isClassOf_comp_twist (m n : ℤ) {v : FT} {f g : v ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.twist n))
    (hg : FramedHom.IsClassOf g (FramedTangleB.twist m)) :
    FramedHom.IsClassOf (f ≫ g) (FramedTangleB.twist (m + n)) := by
  obtain rfl : v = [true] := hf.1.1.symm.trans (TangleB.strands_botWord [true])
  obtain rfl := hf.eq (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds n))
  obtain rfl := hg.eq (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds m))
  exact ⟨FramedHom.twist_hasEnds (m + n), FramedHom.comp_mk_twist m n⟩

/-- The strands with different numbers of full turns of the framing have different classes. -/
theorem eq_iff_of_isClassOf_twist {m n : ℤ} {v : FT} {f g : v ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.twist n))
    (hg : FramedHom.IsClassOf g (FramedTangleB.twist m)) : f = g ↔ n = m := by
  obtain rfl : v = [true] := hf.1.1.symm.trans (TangleB.strands_botWord [true])
  obtain rfl := hf.eq (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds n))
  obtain rfl := hg.eq (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds m))
  exact FramedHom.mk_twist_eq_mk_twist_iff n m

/-- The class of the strand whose framing makes no turn is an identity. With the two tests
above, the full turns of the framing are a copy of the integers among the endomorphisms of the
generating object. -/
theorem eq_id_of_isClassOf_twist_zero {v : FT} {f : v ⟶ v}
    (hf : FramedHom.IsClassOf f (FramedTangleB.twist 0)) : f = 𝟙 v := by
  obtain rfl : v = [true] := hf.1.1.symm.trans (TangleB.strands_botWord [true])
  have e : FramedTangleB.twist 0 = FramedTangleB.strands [true] := by
    unfold FramedTangleB.twist FramedTangleB.strands
    dsimp only
    congr 1
    funext _ t
    exact TangleB.Curve.turningFrame_zero_turns t
  rw [e] at hf
  exact hf.eq (isClassOf_id _)

/-! ### Endomorphisms of the empty word -/

/-- The class of the round circle is an endomorphism of the empty word, and it is not the
identity. -/
theorem exists_isClassOf_ring_ne_id :
    ∃ (v : FT) (f : v ⟶ v),
      List.length v = 0 ∧ FramedHom.IsClassOf f FramedTangleB.ring ∧ f ≠ 𝟙 v := by
  have hr : FramedTangleB.ring.HasEnds [] [] :=
    ⟨FramedTangleB.ring_botWord, FramedTangleB.ring_topWord⟩
  refine ⟨([] : List Bool), FramedHom.mk _ hr, rfl, FramedHom.isClassOf_mk _ _, fun e => ?_⟩
  have h : FramedHom.IsClassOf (FramedHom.mk _ hr) (FramedTangleB.strands []) := by
    rw [e]
    exact FramedHom.isClassOf_mk _ _
  have := ((FramedHom.isClassOf_mk _ hr).components h).2
  revert this
  decide

/-! ### Generation -/

/-- Every morphism is built from vertical strands, crossings, cups and caps by composition and
by placing side by side: a property of morphisms that the identities and the classes of the
crossings, the cups and the caps have, and that is kept by composites and by tensor products of
classes, holds for all morphisms. -/
theorem hom_induction (P : ∀ {v w : FT}, (v ⟶ w) → Prop) (hid : ∀ v : FT, P (𝟙 v))
    (hcrossing : ∀ (p up₀ up₁ : Bool) {v w : FT} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.crossing p up₀ up₁) → P f)
    (hcup : ∀ (s : Bool) {v w : FT} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.cup s) → P f)
    (hcap : ∀ (s : Bool) {v w : FT} (f : v ⟶ w),
      FramedHom.IsClassOf f (FramedTangleB.cap s) → P f)
    (hcomp : ∀ {u v w : FT} (f : u ⟶ v) (g : v ⟶ w), P f → P g → P (f ≫ g))
    (htensor : ∀ {u v w z x y : FT} (f : u ⟶ v) (g : w ⟶ z) (h : x ⟶ y),
      FramedHom.IsTensor f g h → P f → P g → P h)
    {v w : FT} (f : v ⟶ w) : P f := by
  have key : ∀ {v w : List Bool} (f : FramedHom v w), FramedHom.IsGenerated f →
      P (v := v) (w := w) f := by
    intro v w f hf
    induction hf with
    | strands v => exact hid v
    | crossing p s t => exact hcrossing p (!s) (!t) _ (FramedHom.isClassOf_mk _ _)
    | cup s => exact hcup s _ (FramedHom.isClassOf_mk _ _)
    | cap s => exact hcap s _ (FramedHom.isClassOf_mk _ _)
    | comp _ _ ihf ihg => exact hcomp _ _ ihf ihg
    | tensor _ _ ihf ihg => exact htensor _ _ _ (FramedHom.isTensor_tensor _ _) ihf ihg
  exact key f (FramedHom.isGenerated f)

/-! ### The elementary morphisms -/

/-- The crossings are morphisms: the crossing of a strand of sign `s` with a strand of sign `t`,
of either kind `p`, is a member of a morphism from the word `[s, t]` to the word `[t, s]`. -/
theorem exists_isClassOf_crossing (p s t : Bool) :
    ∃ (v w : FT) (f : v ⟶ w), v = [s, t] ∧ w = [t, s] ∧
      FramedHom.IsClassOf f (FramedTangleB.crossing p (!s) (!t)) :=
  ⟨[s, t], [t, s], FramedHom.crossing p s t, rfl, rfl, FramedHom.isClassOf_mk _ _⟩

/-- The cup of sign `s` is a member of a morphism from the empty word to the word `[s, !s]`. -/
theorem exists_isClassOf_cup (s : Bool) :
    ∃ (v w : FT) (f : v ⟶ w), v = [] ∧ w = [s, !s] ∧
      FramedHom.IsClassOf f (FramedTangleB.cup s) :=
  ⟨[], [s, !s], FramedHom.cup s, rfl, rfl, FramedHom.isClassOf_mk _ _⟩

/-- The cap of sign `s` is a member of a morphism from the word `[!s, s]` to the empty word. -/
theorem exists_isClassOf_cap (s : Bool) :
    ∃ (v w : FT) (f : v ⟶ w), v = [!s, s] ∧ w = [] ∧
      FramedHom.IsClassOf f (FramedTangleB.cap s) :=
  ⟨[!s, s], [], FramedHom.cap s, rfl, rfl, FramedHom.isClassOf_mk _ _⟩

/-- The strand directed downwards whose framing makes `n` full turns is a member of an
endomorphism of the word `[true]`. -/
theorem exists_isClassOf_twist (n : ℤ) :
    ∃ (v : FT) (f : v ⟶ v), v = [true] ∧ FramedHom.IsClassOf f (FramedTangleB.twist n) :=
  ⟨[true], FramedHom.mk _ (FramedHom.twist_hasEnds n), rfl, FramedHom.isClassOf_mk _ _⟩

/-! ### The endomorphisms of the empty word are the classes of the framed links -/

/-- Two members of one morphism have the same number of arcs and the same number of circles. -/
theorem components_of_isClassOf {v w : FT} {f : v ⟶ w} {a c a' c' : ℕ} {S : FramedTangleB a c}
    {T : FramedTangleB a' c'} (hS : FramedHom.IsClassOf f S) (hT : FramedHom.IsClassOf f T) :
    a = a' ∧ c = c' :=
  hS.components hT

/-- A framed link, that is a framed tangle without arcs, is a member of exactly one endomorphism
of the empty word. -/
theorem existsUnique_isClassOf_of_no_arcs {c : ℕ} (L : FramedTangleB 0 c) {v : FT}
    (hv : List.length v = 0) : ∃! f : v ⟶ v, FramedHom.IsClassOf f L := by
  obtain rfl : v = [] := List.length_eq_zero_iff.1 hv
  have h := L.length_topWord_add_length_botWord
  exact existsUnique_isClassOf L
    ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩

/-- Every endomorphism of the empty word is the class of a framed link: it has a member without
arcs (by `two_mul_arcs_of_isClassOf` none of its members has an arc). With the test
`eq_iff_freeEndIsotopic`, the endomorphisms of the empty word are the isotopy classes of the
framed links. -/
theorem exists_isClassOf_no_arcs {v : FT} (hv : List.length v = 0) (f : v ⟶ v) :
    ∃ (c : ℕ) (L : FramedTangleB 0 c), FramedHom.IsClassOf f L := by
  obtain ⟨a, c, T, hT, -⟩ := exists_isClassOf f
  have h := two_mul_arcs_of_isClassOf hT
  obtain rfl : a = 0 := by omega
  exact ⟨c, T, hT⟩

/-! ### Members, signs and the order of the letters -/

/-- The members of a morphism go from its source to its target, letter by letter from the left to
the right, with the letter `true` where the strand is directed downwards at that end. -/
theorem words_of_isMember {v w : FT} {f : v ⟶ w} {a c : ℕ} {T : FramedTangleB a c}
    (h : FT.IsMember f T) : T.botWord = v ∧ T.topWord = w :=
  words_of_isClassOf h

/-- The identity of the generating object `[false]` has as a member a strand that climbs from the
bottom line to the top line, and a strand that descends is no member of it; for `[true]` it is
the other way round. -/
theorem isMember_id_iff_eq (s t : Bool) :
    FT.IsMember (CategoryStruct.id (obj := FT) [s]) (FramedTangleB.strands [t]) ↔ s = t := by
  constructor
  · intro h
    have hw := (words_of_isMember h).1
    rw [show (FramedTangleB.strands [t]).botWord = [t] from TangleB.strands_botWord [t]] at hw
    exact (List.cons.inj hw).1.symm
  · rintro rfl
    exact isClassOf_id _

/-- The letters are read from the left: the strands over `1/2` and `3/2` of a member of the
identity of `[false, true]` are the upward and the downward one, so the vertical strands of the
word `[true, false]` are no member of it. -/
theorem not_isMember_id_swapped :
    FT.IsMember (CategoryStruct.id (obj := FT) [false, true])
        (FramedTangleB.strands [false, true]) ∧
      ¬ FT.IsMember (CategoryStruct.id (obj := FT) [false, true])
        (FramedTangleB.strands [true, false]) := by
  refine ⟨isClassOf_id _, fun h => ?_⟩
  have hw := (words_of_isMember h).1
  rw [show (FramedTangleB.strands [true, false]).botWord = [true, false] from
    TangleB.strands_botWord [true, false]] at hw
  exact absurd hw (by decide)

/-- The framing is part of a morphism: a strand whose framing makes a number of full turns other
than zero is no member of the identity. -/
theorem not_isMember_id_twist (n : ℤ) (hn : n ≠ 0) :
    ¬ FT.IsMember (CategoryStruct.id (obj := FT) [true]) (FramedTangleB.twist n) := fun h =>
  FramedHom.mk_twist_ne_strands hn ((FramedHom.isClassOf_mk _ _).eq h)

/-- Members are isotopic: no morphism has both crossings of two strands as members. -/
theorem not_isMember_both_crossings (s t : Bool) {v w : FT} (f : v ⟶ w) :
    ¬ (FT.IsMember f (FramedTangleB.crossing true (!s) (!t)) ∧
      FT.IsMember f (FramedTangleB.crossing false (!s) (!t))) := fun h =>
  ne_of_isClassOf_crossing s t h.1 h.2 rfl

/-- Composition stacks members without a turn in between: the second morphism is on top. -/
theorem isMember_comp {u v w : FT} {f : u ⟶ v} {g : v ⟶ w} {a₁ c₁ a₂ c₂ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FT.IsMember f S) (hT : FT.IsMember g T) (hU : T.IsProduct S U) :
    FT.IsMember (f ≫ g) U :=
  isClassOf_comp hS hT hU

end TangleB.FramedCategorySanity

namespace TangleB.FramedCategorySanity

open CategoryTheory
open scoped ContDiff

/-! ### The vector of the framing at the end points

The members of the morphisms carry the framing vector `(0, -1, 0)` at their end points; other
authors prescribe the vector `(1, 0, 0)` there. A framing with the end vector `(1, 0, 0)`
(`TangleB.IsFraming`) becomes a framed tangle of this library by a quarter turn about the
vertical axis near the bottom and the top face (`FramedTangleB.IsQuarterTurnOf`). The tests
below read the morphisms, the identities and the composition through this quarter turn. -/

/-- All the quarter turns of one framing with the end vector `(1, 0, 0)` are members of the
same morphism: the quarter turn is canonical up to isotopy. -/
theorem isClassOf_of_isQuarterTurnOf {v w : FT} {f : v ⟶ w} {a c : ℕ} {G G' : FramedTangleB a c}
    {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hf : FramedHom.IsClassOf f G) (hT : T.IsFraming (1, 0, 0) ν μ)
    (hG : G.IsQuarterTurnOf T ν μ) (hG' : G'.IsQuarterTurnOf T ν μ) :
    FramedHom.IsClassOf f G' :=
  hf.of_isQuarterTurnOf hT hG hG'

/-- A framing with the end vector `(1, 0, 0)` of a tangle from `v` to `w` that meets the faces
of the box transversally gives exactly one morphism from `v` to `w`: the class of its quarter
turns. -/
theorem existsUnique_isClassOf_isQuarterTurnOf {v w : FT} {a c : ℕ} {T : TangleB a c}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hT : T.IsFraming (1, 0, 0) ν μ)
    (ht : T.HasTransversalEnds) (hv : T.botWord = v) (hw : T.topWord = w) :
    ∃! f : v ⟶ w, ∃ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ ∧ FramedHom.IsClassOf f G := by
  obtain ⟨G, hG⟩ := hT.exists_isQuarterTurnOf ht
  have he : G.HasEnds v w := by
    have h := hG.hasEnds
    rw [hv, hw] at h
    exact h
  refine ⟨FramedHom.mk G he, ⟨G, hG, FramedHom.isClassOf_mk G he⟩, ?_⟩
  rintro f ⟨G', hG', hf⟩
  exact hf.eq ((FramedHom.isClassOf_mk G he).of_isQuarterTurnOf hT hG hG')

/-- Every morphism from `v` to `w` is the class of the quarter turns of a framing with the end
vector `(1, 0, 0)` of a tangle from `v` to `w` that meets the faces of the box transversally. -/
theorem exists_isClassOf_isQuarterTurnOf {v w : FT} (f : v ⟶ w) :
    ∃ (a c : ℕ) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
      (G : FramedTangleB a c), T.IsFraming (1, 0, 0) ν μ ∧ T.HasTransversalEnds ∧
        T.botWord = v ∧ T.topWord = w ∧ G.IsQuarterTurnOf T ν μ ∧ FramedHom.IsClassOf f G := by
  obtain ⟨a, c, T, ν, μ, G, hfr, ht, hq, hG⟩ := FramedHom.exists_isClassOf_isQuarterTurnOf f
  have he := hG.1
  have hT := hq.1
  subst hT
  exact ⟨a, c, G.toTangleB, ν, μ, G, hfr, ht, he.1, he.2, hq, hG⟩

/-- Isotopic framings with the end vector `(1, 0, 0)` give the same morphism: the quarter
turns of the framings at the two ends of a smooth family of framings with the end vector
`(1, 0, 0)`, along a smooth family of tangles that meet the faces of the box transversally,
are members of one morphism. -/
theorem eq_of_isQuarterTurnOf_family {v w : FT} {f g : v ⟶ w} {a c : ℕ} {F : ℝ → TangleB a c}
    (hF : TangleB.IsSmoothFamily F) {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).HasTransversalEnds) {G₀ G₁ : FramedTangleB a c}
    (h₀ : G₀.IsQuarterTurnOf (F 0) (ν 0) (μ 0)) (h₁ : G₁.IsQuarterTurnOf (F 1) (ν 1) (μ 1))
    (hf : FramedHom.IsClassOf f G₀) (hg : FramedHom.IsClassOf g G₁) : f = g :=
  FramedHom.eq_of_isQuarterTurnOf_family hF hν hμ hfr ht h₀ h₁ hf hg

/-- The identity of a word, read with the end vector `(1, 0, 0)`: the constant field
`(1, 0, 0)` is a framing of the vertical strands, the framed vertical strands are a quarter
turn of it, and every quarter turn of it is a member of the identity. -/
theorem id_isQuarterTurnOf (v : FT) :
    (TangleB.strands v).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) ∧
      (FramedTangleB.strands v).IsQuarterTurnOf (TangleB.strands v) (fun _ _ => (1, 0, 0))
        (fun _ _ => (1, 0, 0)) ∧
      ∀ G : FramedTangleB (List.length v) 0, G.IsQuarterTurnOf (TangleB.strands v)
        (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) → FramedHom.IsClassOf (𝟙 v) G :=
  ⟨isFraming_strands v, FramedTangleB.isQuarterTurnOf_strands v,
    fun _ hG => (isClassOf_id v).of_isQuarterTurnOf (isFraming_strands v)
      (FramedTangleB.isQuarterTurnOf_strands v) hG⟩

/-- The composition, read with the end vector `(1, 0, 0)`: if a framing with the end vector
`(1, 0, 0)` is a second such framing put on top of a first one, then its quarter turns are
members of the composite of the morphism of the quarter turns of the first with the morphism
of the quarter turns of the second. -/
theorem isClassOf_comp_of_isQuarterTurnOf {u v w : FT} {f : u ⟶ v} {g : v ⟶ w}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : TangleB a₁ c₁} {T : TangleB a₂ c₂} {U : TangleB a c}
    {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ} {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ}
    {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ} {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htS : S.HasTransversalEnds)
    (htT : T.HasTransversalEnds) (hP : T.IsProduct S U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S.height), q.2)) ''
        T.frameSet νT μT)
    {GS : FramedTangleB a₁ c₁} {GT : FramedTangleB a₂ c₂} {GU : FramedTangleB a c}
    (hGS : GS.IsQuarterTurnOf S νS μS) (hGT : GT.IsQuarterTurnOf T νT μT)
    (hGU : GU.IsQuarterTurnOf U νU μU) (hf : FramedHom.IsClassOf f GS)
    (hg : FramedHom.IsClassOf g GT) : FramedHom.IsClassOf (f ≫ g) GU :=
  FramedHom.isClassOf_comp_of_isQuarterTurnOf hS hT hU htS htT hP hfr hGS hGT hGU hf hg

end TangleB.FramedCategorySanity

namespace TangleB.FramedCategorySanity

open CategoryTheory

/-! ### What a morphism forgets and what it remembers -/

/-- A morphism forgets the sizes of the box and lets the ends slide on their lines: every straight
strand in the blackboard framing that descends from some point of the top line to some point of
the bottom line, in a box of any width and height, is a member of the identity of `[true]`. -/
theorem isMember_id_slantedStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Set.Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Set.Ioo (0 : ℝ) w) :
    FT.IsMember (CategoryStruct.id (obj := FT) [true])
      (FramedTangleB.slantedStrand w h hw hh x₀ x₁ h₀ h₁) := by
  have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have e : (FramedTangleB.strands [true]).IsReparam
      (FramedTangleB.slantedStrand 1 1 one_pos one_pos (1 / 2) (1 / 2) hm hm) :=
    FramedTangleB.isReparam_of_eqOn
      (show max (1 : ℝ) (([true] : List Bool).length : ℝ) = 1 by simp) rfl
      (fun i t _ => by
        rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
        change ((1 / 2 : ℝ) + (1 / 2 - 1 / 2) * t, (0 : ℝ), (1 : ℝ) * (1 - t)) =
          TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t
        simp [TangleB.Curve.strand])
      (fun j => j.elim0) (fun _ _ _ => rfl) (fun j => j.elim0)
  have i := (FramedTangleB.fixedEndIsotopic_of_isReparam e).1.isotopic.freeEndIsotopic.trans
    (FramedTangleB.freeEndIsotopic_slantedStrand 1 1 w h one_pos one_pos hw hh (1 / 2) (1 / 2)
      x₀ x₁ hm hm h₀ h₁)
  have he := i.hasEnds ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩
  exact ⟨he, (FramedHom.mk_eq_mk_iff _ he).2 i⟩

/-- A morphism keeps every turn of the framing of a closed component: circles with different
self-linking numbers are members of different endomorphisms of the empty word. So the framings
of the unknot give as many morphisms as there are integers. -/
theorem not_isMember_twistedRing_both (k k' : ℤ) (hk : k ≠ k') {v : FT} (f : v ⟶ v) :
    ¬ (FT.IsMember f (FramedTangleB.twistedRing k) ∧
      FT.IsMember f (FramedTangleB.twistedRing k')) := fun h =>
  hk ((FramedTangleB.freeEndIsotopic_twistedRing_iff k k').1
    (FramedHom.IsClassOf.freeEndIsotopic h.1 h.2))

/-- Every such framed circle is a member of an endomorphism of the empty word. -/
theorem exists_isMember_twistedRing (k : ℤ) :
    ∃ (v : FT) (f : v ⟶ v), List.length v = 0 ∧
      FT.IsMember f (FramedTangleB.twistedRing k) :=
  let ⟨f, hf, _⟩ := existsUnique_isClassOf_of_no_arcs (FramedTangleB.twistedRing k)
    (v := ([] : List Bool)) rfl
  ⟨([] : List Bool), f, rfl, hf⟩

/-- A closed component is not lost: the round circle is no member of the identity of the empty
word. -/
theorem not_isMember_id_ring :
    ¬ FT.IsMember (CategoryStruct.id (obj := FT) []) FramedTangleB.ring := fun h => by
  have := (components_of_isClassOf h (isClassOf_id ([] : List Bool))).2
  simp at this

/-- Two strands are not allowed to pass through each other, also not where they end: if `f` has
the crossing of two strands of one sign as a member, the two vertical strands are no member of
`f ≫ f`. -/
theorem not_isMember_comp_self_crossing (s : Bool) {v : FT} (f : v ⟶ v)
    (hf : FT.IsMember f (FramedTangleB.crossing true (!s) (!s))) :
    ¬ FT.IsMember (f ≫ f) (FramedTangleB.strands [s, s]) := fun h => by
  obtain rfl : v = [s, s] := h.1.1.symm.trans (TangleB.strands_botWord [s, s])
  exact comp_self_ne_id_of_isClassOf_crossing s hf (h.eq (isClassOf_id _))

/-- A morphism remembers linking: a framed Hopf link and two framed circles lying side by side
are never members of one morphism, whatever their framings. -/
theorem not_isMember_hopf_split {v w : FT} (f : v ⟶ w) (S T : FramedTangleB 0 2)
    (hS : S.toTangleB = TangleB.hopfCircles) (hT : T.toTangleB = TangleB.splitCircles) :
    ¬ (FT.IsMember f S ∧ FT.IsMember f T) := by
  rintro ⟨h, h'⟩
  have i := (FramedHom.IsClassOf.freeEndIsotopic h h').toTangleB
  rw [hS, hT] at i
  exact TangleB.not_freeEndIsotopic_hopfCircles_splitCircles.2.2.2.2.2.2.2.2.2.2 i

/-- Framed links of both shapes exist, so the Hopf link and the two split circles give two
different endomorphisms of the empty word. -/
theorem exists_isMember_hopf_ne_split :
    ∃ (v : FT) (f g : v ⟶ v) (S T : FramedTangleB 0 2),
      S.toTangleB = TangleB.hopfCircles ∧ T.toTangleB = TangleB.splitCircles ∧
        FT.IsMember f S ∧ FT.IsMember g T ∧ f ≠ g := by
  have hring : ∀ (c r z t k : ℝ), ((0, 0, 1) : ℝ × ℝ × ℝ) ≠ k • deriv (ringCurve c r z) t := by
    intro c r z t k e
    rw [deriv_ringCurve] at e
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have hcirc : ∀ (t k : ℝ),
      ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ k • deriv (Curve.circle (3 / 2) 1 (1 / 2)) t := by
    intro t k e
    rw [Curve.deriv_circle] at e
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  let S : FramedTangleB 0 2 :=
    { TangleB.hopfCircles with
      arcFrame := fun i => i.elim0
      circleFrame := fun j _ => ![(0, 0, 1), (0, -1, 0)] j
      arcFrame_not_tangent := fun i => i.elim0
      arcFrame_zero := fun i => i.elim0
      arcFrame_one := fun i => i.elim0
      arcFrame_contDiff := fun i => i.elim0
      circleFrame_not_tangent :=
        Fin.forall_fin_two.2 ⟨fun t k => hring _ _ _ t k, fun t k => hcirc t k⟩
      circleFrame_periodic := fun _ _ => rfl
      circleFrame_contDiff := fun _ => contDiff_const }
  let T : FramedTangleB 0 2 :=
    { TangleB.splitCircles with
      arcFrame := fun i => i.elim0
      circleFrame := fun _ _ => (0, 0, 1)
      arcFrame_not_tangent := fun i => i.elim0
      arcFrame_zero := fun i => i.elim0
      arcFrame_one := fun i => i.elim0
      arcFrame_contDiff := fun i => i.elim0
      circleFrame_not_tangent :=
        Fin.forall_fin_two.2 ⟨fun t k => hring _ _ _ t k, fun t k => hring _ _ _ t k⟩
      circleFrame_periodic := fun _ _ => rfl
      circleFrame_contDiff := fun _ => contDiff_const }
  obtain ⟨f, hf, -⟩ := existsUnique_isClassOf_of_no_arcs S (v := ([] : List Bool)) rfl
  obtain ⟨g, hg, -⟩ := existsUnique_isClassOf_of_no_arcs T (v := ([] : List Bool)) rfl
  exact ⟨([] : List Bool), f, g, S, T, rfl, rfl, hf, hg,
    fun e => not_isMember_hopf_split f S T rfl rfl ⟨hf, e ▸ hg⟩⟩

end TangleB.FramedCategorySanity
