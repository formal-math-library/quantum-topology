/-
Tests of `Canon.Tangle.FramedMonoidal`: the tensor product of two sign words is the first word
followed by the second, so the numbers of strands add up, the unit is the empty word, and the
tensor product of words is not commutative; the tensor product of two morphisms is the class of
a member of the first with a member of the second placed to its right and no other class,
whatever the members, and likewise for the two whiskerings; in coordinates the strand of the
first factor stands over the smaller first coordinate; the numbers of arcs and of circles add
up, so two copies of the round circle side by side are not one round circle; a crossing with a
strand to its right is not the strand with the crossing to its right; the associators and the
unitors are classes of vertical strands; with its tensor product the constructed category has
the property `TangleB.FramedHom.IsClassMap` that singles out the monoidal category of framed
tangles; and the tensor product is read through the quarter turn on framings with the end
vector `(1, 0, 0)`; the tensor product of two turned strands carries the turns of both factors,
unchanged; neighbouring crossings satisfy the braid relation; the one-letter words of the two signs
are dual to each other by the cups and the caps; the identity of the unit object is the class of the
empty tangle; and the endomorphisms of the unit object are the isotopy classes of framed links, with
the tensor product equal to the composition and commutative.
-/
import Canon.Tangle.FramedMonoidal
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Models.EndFraming.Classes

namespace TangleB.FramedMonoidalSanity

open CategoryTheory MonoidalCategory

/-! ### The tensor product of words -/

/-- The tensor product of two words is the first word followed by the second. -/
theorem tensorObj_eq_append (v w : List Bool) : FT.of v ⊗ FT.of w = FT.of (v ++ w) :=
  rfl

/-- A value: one strand directed downwards followed by two strands directed upwards. -/
theorem tensorObj_true_false_false :
    FT.of [true] ⊗ FT.of [false, false] = FT.of [true, false, false] :=
  rfl

/-- The tensor product of words is not commutative: a strand directed downwards to the left of
a strand directed upwards is not the same word as the two strands in the other order. -/
theorem tensorObj_ne_swap : FT.of [true] ⊗ FT.of [false] ≠ FT.of [false] ⊗ FT.of [true] := by
  show ([true, false] : List Bool) ≠ [false, true]
  decide

/-- The numbers of strands add up: the length of the tensor product of two words is the sum of
their lengths, the source's `m ⊗ n = m + n`. -/
theorem length_tensorObj (v w : FT) :
    List.length (v ⊗ w : FT) = List.length v + List.length w :=
  List.length_append

/-- The unit object is the empty word, the word without strands. -/
theorem tensorUnit_eq_nil : 𝟙_ FT = FT.of [] :=
  rfl

/-- The empty word is a unit of the tensor product of words on both sides. -/
theorem tensorUnit_tensorObj (v : FT) : 𝟙_ FT ⊗ v = v ∧ v ⊗ 𝟙_ FT = v :=
  ⟨rfl, List.append_nil v⟩

/-! ### The tensor product of morphisms -/

/-- Any two morphisms have members of which the second can be placed to the right of the
first. -/
theorem exists_isTensor {u v w z : FT} (f : u ⟶ v) (g : w ⟶ z) :
    ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁) (T : FramedTangleB a₂ c₂)
      (U : FramedTangleB a c),
      FramedHom.IsClassOf f S ∧ FramedHom.IsClassOf g T ∧ S.IsTensor T U := by
  obtain ⟨h, a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, -, hU⟩ := FramedHom.exists_isTensor f g
  exact ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU⟩

/-- The tensor product `f ⊗ₘ g` is the class of a member of `g` placed to the right of a member
of `f`, whatever the members: the first morphism is on the left. -/
theorem isClassOf_tensorHom {u v w z : FT} {f : u ⟶ v} {g : w ⟶ z} {a₁ c₁ a₂ c₂ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hf : FramedHom.IsClassOf f S) (hg : FramedHom.IsClassOf g T) (hU : S.IsTensor T U) :
    FramedHom.IsClassOf (f ⊗ₘ g) U := by
  obtain ⟨hS, rfl⟩ := hf
  obtain ⟨hT, rfl⟩ := hg
  have hends := hU.hasEnds hS hT
  exact ⟨hends, FramedHom.tensor_mk hS hT hU hends⟩

/-- The tensor product `f ⊗ₘ g` is the only class that is a tensor product of `f` and `g`: the
class chosen in the definition of the tensor product is the only one that could be chosen. -/
theorem isTensor_iff {u v w z : FT} (f : u ⟶ v) (g : w ⟶ z) (h : u ⊗ w ⟶ v ⊗ z) :
    FramedHom.IsTensor f g h ↔ h = f ⊗ₘ g :=
  FramedHom.isTensor_iff f g h

/-- The whiskering `v ◁ g` is the class of a member of `g` placed to the right of the vertical
strands on `v`. -/
theorem isClassOf_whiskerLeft (v : FT) {w z : FT} {g : w ⟶ z} {a₂ c₂ a c : ℕ}
    {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c} (hg : FramedHom.IsClassOf g T)
    (hU : (FramedTangleB.strands v).IsTensor T U) : FramedHom.IsClassOf (v ◁ g) U := by
  rw [← id_tensorHom]
  exact isClassOf_tensorHom (FramedHom.isClassOf_mk _ _) hg hU

/-- The whiskering `f ▷ w` is the class of the vertical strands on `w` placed to the right of a
member of `f`. -/
theorem isClassOf_whiskerRight {u v : FT} {f : u ⟶ v} (w : FT) {a₁ c₁ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {U : FramedTangleB a c} (hf : FramedHom.IsClassOf f S)
    (hU : S.IsTensor (FramedTangleB.strands w) U) : FramedHom.IsClassOf (f ▷ w) U := by
  rw [← tensorHom_id]
  exact isClassOf_tensorHom hf (FramedHom.isClassOf_mk _ _) hU

/-- The first factor stands on the left, over the smaller first coordinate. The tensor product
of the identity of the word `[true]` with the identity of the word `[false]` has a member with
two arcs: the first is the vertical segment over the point `(1/2, 0)` run downwards, the strand
of the first factor, and the second is the vertical segment over the point `(3/2, 0)` run
upwards, the strand of the second factor. -/
theorem id_true_tensorHom_id_false :
    ∃ T : FramedTangleB 2 0,
      FramedHom.IsClassOf (𝟙 (FT.of [true]) ⊗ₘ 𝟙 (FT.of [false])) T ∧
        (∀ t : ℝ, T.arc 0 t = ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) ∧
        ∀ t : ℝ, T.arc 1 t = ((3 / 2 : ℝ), (0 : ℝ), t) := by
  refine ⟨FramedTangleB.strands [true, false], ?_, fun t => ?_, fun t => ?_⟩
  · rw [id_tensorHom_id]
    exact FramedHom.isClassOf_mk _ _
  · change TangleB.Curve.strand (1 / 2 + ((0 : Fin 2) : ℕ)) 1 true t = _
    simp [TangleB.Curve.strand]
  · change TangleB.Curve.strand (1 / 2 + ((1 : Fin 2) : ℕ)) 1 false t = _
    simp [TangleB.Curve.strand]
    norm_num

/-! ### The components of a tensor product -/

/-- The numbers of arcs and of circles add up: if a member of `f` has `a₁` arcs and `c₁` circles
and a member of `g` has `a₂` arcs and `c₂` circles, then every member of `f ⊗ₘ g` has `a₁ + a₂`
arcs and `c₁ + c₂` circles. -/
theorem components_of_isClassOf_tensorHom {u v w z : FT} {f : u ⟶ v} {g : w ⟶ z}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hf : FramedHom.IsClassOf f S) (hg : FramedHom.IsClassOf g T)
    (hU : FramedHom.IsClassOf (f ⊗ₘ g) U) : a = a₁ + a₂ ∧ c = c₁ + c₂ := by
  obtain ⟨S', iS, -, hS1, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨T', iT, -, hT1, -⟩ := T.exists_isotopic_height_eq_one
  have hV := FramedTangleB.isTensor_tensor S' T' (hS1.trans hT1.symm)
  have h := (isClassOf_tensorHom (hf.of_freeEndIsotopic iS.freeEndIsotopic)
    (hg.of_freeEndIsotopic iT.freeEndIsotopic) hV).components hU
  exact ⟨h.1.symm, h.2.symm⟩

/-- Two copies of the round circle side by side are not one round circle: the round circle is
not a member of the tensor product of its class with itself. -/
theorem not_isClassOf_tensorHom_ring {v : FT} {r : v ⟶ v}
    (hr : FramedHom.IsClassOf r FramedTangleB.ring) :
    ¬ FramedHom.IsClassOf (r ⊗ₘ r) FramedTangleB.ring := fun h => by
  have := (components_of_isClassOf_tensorHom hr hr h).2
  omega

/-! ### Left and right -/

/-- The tensor product has a left and a right: the class of a crossing of two strands of the
sign `s` with a vertical strand to its right is not the class of the vertical strand with the
crossing to its right. -/
theorem tensorHom_crossing_id_ne (s : Bool) {b : FT.of [s, s] ⟶ FT.of [s, s]}
    (hb : FramedHom.IsClassOf b (FramedTangleB.crossing true (!s) (!s))) :
    (b ⊗ₘ 𝟙 (FT.of [s]) : FT.of [s, s, s] ⟶ FT.of [s, s, s]) ≠ 𝟙 (FT.of [s]) ⊗ₘ b := by
  obtain rfl : b = FramedHom.crossing true s s := hb.eq (FramedHom.isClassOf_mk _ _)
  intro e
  have e' : FramedHom.tensor (FramedHom.crossing true s s) (FramedHom.strands [s]) =
      FramedHom.tensor (FramedHom.strands [s]) (FramedHom.crossing true s s) := e
  apply FramedHom.comp_tensor_crossing_ne s
  rw [e']

/-! ### The associators and the unitors -/

/-- The associators are classes of vertical strands. -/
theorem isClassOf_associator_hom (u v w : FT) :
    FramedHom.IsClassOf (α_ u v w).hom (FramedTangleB.strands ((u ⊗ v) ⊗ w : FT)) :=
  ⟨_, FramedHom.eqToHom_eq_mk (List.append_assoc u v w)⟩

/-- The left unitors are classes of vertical strands. -/
theorem isClassOf_leftUnitor_hom (v : FT) :
    FramedHom.IsClassOf (λ_ v).hom (FramedTangleB.strands v) :=
  FramedHom.isClassOf_mk _ _

/-- The right unitors are classes of vertical strands. -/
theorem isClassOf_rightUnitor_hom (v : FT) :
    FramedHom.IsClassOf (ρ_ v).hom (FramedTangleB.strands v) :=
  ⟨_, FramedHom.eqToHom_eq_mk' (List.append_nil v)⟩

/-! ### The constructed tensor product is that of the category of framed tangles -/

/-- The category of framed tangles with its tensor product has the property
`TangleB.FramedHom.IsClassMap`: the tensor product of words is the concatenation, the unit is
the empty word, the tensor product of two morphisms is the one class of a member of the first
with a member of the second placed to its right, and the associators and the unitors are
classes of vertical strands. -/
theorem isClassMap :
    @FramedHom.IsClassMap (inferInstance : Category FT) (inferInstance : MonoidalCategory FT)
      (fun f => f) :=
  FramedHom.isClassMap_id

end TangleB.FramedMonoidalSanity

namespace TangleB.FramedMonoidalSanity

open CategoryTheory MonoidalCategory

/-! ### The vector of the framing at the end points

The members of the morphisms carry the framing vector `(0, -1, 0)` at their end points, where
the source prescribes the vector `(1, 0, 0)`. A framing with the end vector `(1, 0, 0)`
(`TangleB.IsFraming`) becomes a framed tangle of this library by a quarter turn about the
vertical axis near the bottom and the top face (`FramedTangleB.IsQuarterTurnOf`). The test below
reads the tensor product through this quarter turn. -/

/-- The tensor product, read with the end vector `(1, 0, 0)`: if a framing with the end vector
`(1, 0, 0)` is a first such framing with a second one placed to its right, then its quarter
turns are members of the tensor product of the morphism of the quarter turns of the first with
the morphism of the quarter turns of the second. -/
theorem isClassOf_tensorHom_of_isQuarterTurnOf {u v w z : FT} {f : u ⟶ v} {g : w ⟶ z}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : TangleB a₁ c₁} {T : TangleB a₂ c₂} {U : TangleB a c}
    {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ} {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ}
    {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ} {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htU : U.HasTransversalEnds) (hP : S.IsTensor T U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S.width, 0, 0), q.2)) ''
        T.frameSet νT μT)
    {GS : FramedTangleB a₁ c₁} {GT : FramedTangleB a₂ c₂} {GU : FramedTangleB a c}
    (hGS : GS.IsQuarterTurnOf S νS μS) (hGT : GT.IsQuarterTurnOf T νT μT)
    (hGU : GU.IsQuarterTurnOf U νU μU) (hf : FramedHom.IsClassOf f GS)
    (hg : FramedHom.IsClassOf g GT) : FramedHom.IsClassOf (f ⊗ₘ g) GU :=
  FramedHom.isClassOf_tensor_of_isQuarterTurnOf hS hT hU htU hP hfr hGS hGT hGU hf hg

end TangleB.FramedMonoidalSanity

namespace TangleB.FramedMonoidalSanity

open CategoryTheory MonoidalCategory

/-! ### The second factor is moved without change of crossings or framing -/

/-- Members of one class have the same framing numbers up to a numbering of their arcs. -/
theorem exists_perm_framingNumber_eq_of_isClassOf {v w : List Bool} {f : FramedHom v w} {a c : ℕ}
    {T T' : FramedTangleB a c} (h : f.IsClassOf T) (h' : f.IsClassOf T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨T₁, ⟨p, q, hpq, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h.freeEndIsotopic h'
  exact FramedTangleB.exists_perm_framingNumber_eq hpq.1 hpq.2.1 hpq.2.2.2.2.2.2.1 harc hF hFν
    h₀ h₀' h₁ h₁'

/-- The tensor product keeps the turns of the framing of both factors: if `f` is the strand with
`m` full turns and `g` the strand with `n` full turns, then in every member of `f ⊗ₘ g` one arc
has framing number `m` and the other has framing number `n`. -/
theorem framingNumber_of_isClassOf_tensorHom_twist (m n : ℤ)
    {f g : FT.of [true] ⟶ FT.of [true]} (hf : FramedHom.IsClassOf f (FramedTangleB.twist m))
    (hg : FramedHom.IsClassOf g (FramedTangleB.twist n)) {U : FramedTangleB 2 0}
    (hU : FramedHom.IsClassOf (f ⊗ₘ g) U) :
    ∃ i j : Fin 2, i ≠ j ∧ U.framingNumber i = m ∧ U.framingNumber j = n := by
  have hV := FramedTangleB.isTensor_tensor (FramedTangleB.twist m) (FramedTangleB.twist n) rfl
  obtain ⟨σ, hσ⟩ :=
    exists_perm_framingNumber_eq_of_isClassOf (isClassOf_tensorHom hf hg hV) hU
  refine ⟨σ 0, σ 1, fun e => absurd (σ.injective e) (by decide), (hσ 0).trans ?_,
    (hσ 1).trans ?_⟩
  · exact FramedTangleB.framingNumber_of_turningFrame _ _ (x := 1 / 2 + ((0 : ℕ) : ℝ)) one_pos m
      (fun _ _ => rfl) (fun _ _ => rfl)
  · refine FramedTangleB.framingNumber_of_turningFrame _ _
      (x := 1 / 2 + ((0 : ℕ) : ℝ) + (TangleB.strands [true]).width) one_pos n
      (fun t _ => ?_) (fun _ _ => rfl)
    show TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t +
      ((TangleB.strands [true]).width, 0, 0) = _
    simp [TangleB.Curve.strand]

/-- The braid relation: for three strands of one sign the crossing of the first two, then that of
the last two, then that of the first two is the crossing of the last two, then that of the first
two, then that of the last two. -/
theorem braid_relation (s : Bool) {b : FT.of [s, s] ⟶ FT.of [s, s]}
    (hb : FramedHom.IsClassOf b (FramedTangleB.crossing true (!s) (!s))) :
    ((b ▷ FT.of [s]) ≫ (FT.of [s] ◁ b) ≫ (b ▷ FT.of [s]) :
        FT.of [s, s, s] ⟶ FT.of [s, s, s]) =
      (FT.of [s] ◁ b) ≫ (b ▷ FT.of [s]) ≫ (FT.of [s] ◁ b) := by
  obtain rfl : b = FramedHom.crossing true s s := hb.eq (FramedHom.isClassOf_mk _ _)
  exact FramedHom.yangBaxter_of_isComp_isTensor (fun f g h => (FramedHom.isComp_iff f g h).1)
    (fun f g h => (FramedHom.isTensor_iff f g h).1) s s s

/-! ### The generating object and its dual -/

/-- The dual of the generating object: the one-letter word of the opposite sign is dual to a
one-letter word, by the classes of the cup and the cap. -/
theorem exists_exactPairing_cup_cap (s : Bool) :
    ∃ P : ExactPairing (FT.of [s]) (FT.of [!s]),
      FramedHom.IsClassOf P.coevaluation' (FramedTangleB.cup s) ∧
        FramedHom.IsClassOf P.evaluation' (FramedTangleB.cap s) := by
  have zig := FramedHom.zig_of_isComp_isTensor (fun f g h => (FramedHom.isComp_iff f g h).1)
    (fun f g h => (FramedHom.isTensor_iff f g h).1) s
  have zag := FramedHom.zag_of_isComp_isTensor (fun f g h => (FramedHom.isComp_iff f g h).1)
    (fun f g h => (FramedHom.isTensor_iff f g h).1) s
  have id_comp {u v w : FT} (f : u ⟶ v) (g : v ⟶ w) : f ≫ 𝟙 v ≫ g = f ≫ g := by
    rw [Category.id_comp]
  exact ⟨{ coevaluation' := FramedHom.cup s
           evaluation' := FramedHom.cap s
           coevaluation_evaluation' := (id_comp _ _).trans
             (zag.trans (Category.id_comp (𝟙 (FT.of [!s]))).symm)
           evaluation_coevaluation' := (id_comp _ _).trans
             (zig.trans (Category.id_comp (𝟙 (FT.of [s]))).symm) },
    FramedHom.isClassOf_mk _ _, FramedHom.isClassOf_mk _ _⟩

/-! ### The endomorphisms of the unit object -/

/-- The unit object is the object of the empty tangle: every framed tangle without components, in
a box of any size, is a member of the identity of the unit object. -/
theorem isClassOf_id_tensorUnit (T : FramedTangleB 0 0) : FramedHom.IsClassOf (𝟙 (𝟙_ FT)) T := by
  have h {r : ℝ} (hr : 0 < r) : IsIncrDiffeo fun x : ℝ => r * x :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr, fun y => ⟨y / r, by field_simp⟩⟩
  refine (FramedHom.isClassOf_mk (FramedTangleB.strands []) _).of_freeEndIsotopic
    (FramedTangleB.IsRescaling.isotopic ⟨fun x => T.width * x, fun z => T.height * z,
      ⟨h T.width_pos, h T.height_pos, mul_zero _, ?_, mul_zero _, mul_one _, fun i => i.elim0,
        fun j => j.elim0⟩, fun i => i.elim0, fun j => j.elim0⟩).freeEndIsotopic
  show T.width * (TangleB.strands []).width = T.width
  rw [TangleB.strands_nil_width, mul_one]

/-- The endomorphisms of the unit object are the framed links up to isotopy: the quotient of the
framed tangles without arcs by isotopy is in bijection with them, each framed link being a member
of its image. -/
theorem endomorphisms_tensorUnit_equiv_framedLinks :
    ∃ e : Quot (fun S S' : Σ c : ℕ, FramedTangleB 0 c =>
        ∃ (c : ℕ) (L L' : FramedTangleB 0 c), S = ⟨c, L⟩ ∧ S' = ⟨c, L'⟩ ∧ L.FreeEndIsotopic L') ≃
        (𝟙_ FT ⟶ 𝟙_ FT),
      ∀ (c : ℕ) (L : FramedTangleB 0 c), FramedHom.IsClassOf (e (Quot.mk _ ⟨c, L⟩)) L := by
  have hends : ∀ {c : ℕ} (L : FramedTangleB 0 c), L.HasEnds [] [] := fun L => by
    have h := L.length_topWord_add_length_botWord
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  refine ⟨Equiv.ofBijective (Quot.lift
    (fun S => (FramedHom.mk S.2 (hends S.2) : FramedHom [] [])) ?_) ⟨?_, ?_⟩,
    fun c L => FramedHom.isClassOf_mk L (hends L)⟩
  · rintro _ _ ⟨c, L, L', rfl, rfl, h⟩
    exact FramedHom.mk_eq_mk_of_freeEndIsotopic _ _ h
  · intro x y e
    obtain ⟨⟨c, L⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨⟨c', L'⟩, rfl⟩ := Quot.exists_rep y
    have h : (FramedHom.mk L (hends L)).IsClassOf L' := ⟨hends L', e⟩
    obtain rfl : c = c' := ((FramedHom.isClassOf_mk L (hends L)).components h).2
    exact Quot.sound ⟨c, L, L', rfl, rfl, (FramedHom.mk_eq_mk_iff _ _).1 e⟩
  · intro f
    obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf f
    obtain ⟨hT, rfl⟩ := hT
    have h := T.length_topWord_add_length_botWord
    have hb : T.botWord.length = 0 := (congrArg List.length hT.1).trans rfl
    have ht : T.topWord.length = 0 := (congrArg List.length hT.2).trans rfl
    obtain rfl : a = 0 := by omega
    exact ⟨Quot.mk _ ⟨c, T⟩, rfl⟩

/-- Framed links: putting one on top of the other is the same as putting them side by side, and
so the endomorphisms of the unit object commute. -/
theorem comp_eq_tensorHom_and_comm (f g : 𝟙_ FT ⟶ 𝟙_ FT) :
    f ≫ g = (f ⊗ₘ g : 𝟙_ FT ⟶ 𝟙_ FT) ∧ f ≫ g = g ≫ f := by
  have hf : (f ▷ 𝟙_ FT : 𝟙_ FT ⟶ 𝟙_ FT) = f := eq_of_heq (FramedHom.tensor_strands_nil f)
  have hg : (𝟙_ FT ◁ g : 𝟙_ FT ⟶ 𝟙_ FT) = g := FramedHom.strands_nil_tensor g
  have h1 : (f ⊗ₘ g : 𝟙_ FT ⟶ 𝟙_ FT) = f ≫ g :=
    (tensorHom_def f g).trans (congrArg₂ (fun p q : 𝟙_ FT ⟶ 𝟙_ FT => p ≫ q) hf hg)
  have h2 : (f ⊗ₘ g : 𝟙_ FT ⟶ 𝟙_ FT) = g ≫ f :=
    (tensorHom_def' f g).trans (congrArg₂ (fun p q : 𝟙_ FT ⟶ 𝟙_ FT => p ≫ q) hg hf)
  exact ⟨h1.symm, h1.symm.trans h2⟩

end TangleB.FramedMonoidalSanity
