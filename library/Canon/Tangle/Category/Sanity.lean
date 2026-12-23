/-
Tests of `Canon.Tangle.Category`: classes of framed tangles between two sign words and their
invariants, the classes of the elementary framed tangles, composites and tensor products of
classes, among them the identity law for vertical strands, the curl whose class is the full
turn and the sum of the turns of two twisted strands, the existence and uniqueness of the
composite and of the tensor product of two classes, the monoidal category of classes, and
consequences of `TangleB.IsFramedTangleCategory`, among them that the monoidal category is strict,
that the braiding is determined by its components on one-letter words, that the twist is unique and
that it is compatible with the duals, and the existence of a structure with this property.
-/
import Canon.Tangle.Category
import Canon.TensorCat.Ribbon
import Canon.Lemmas.Tangle.Ribbon.ClassCategory
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.FramedIdentity
import Canon.Lemmas.Tangle.Ribbon.ClassMap
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Lemmas.Tangle.FramedEndSets
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Models.EndFraming.Classes
import Canon.Lemmas.Checks.Witnesses.EndVector.FixedEnds

namespace TangleB.CategorySanity

open CategoryTheory MonoidalCategory

/-! ### Classes and their members -/

/-- Framed tangles that are isotopic with free ends have the same class. -/
theorem mk_eq_mk_of_freeEndIsotopic {v w : List Bool} {a c : ℕ} {T T' : FramedTangleB a c}
    (h : T.HasEnds v w) (h' : T'.HasEnds v w) (hT : T.FreeEndIsotopic T') :
    FramedHom.mk T h = FramedHom.mk T' h' :=
  Quot.sound ⟨a, c, T, T', rfl, rfl, hT⟩

/-- Every class of framed tangles from `v` to `w` is the class of a framed tangle. -/
theorem exists_isClassOf {v w : List Bool} (f : FramedHom v w) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep f
  exact ⟨S.1.1, S.1.2.1, S.1.2.2, S.2, rfl⟩

/-- A framed tangle is a member of its own class. -/
theorem isClassOf_mk {v w : List Bool} {a c : ℕ} (T : FramedTangleB a c) (h : T.HasEnds v w) :
    (FramedHom.mk T h).IsClassOf T :=
  ⟨h, rfl⟩

/-- The members of a class from `v` to `w` have the bottom word `v` and the top word `w`. -/
theorem isClassOf_words {v w : List Bool} {f : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c}
    (h : f.IsClassOf T) : T.botWord = v ∧ T.topWord = w :=
  h.1

/-- Two classes with a common member are equal. -/
theorem eq_of_isClassOf {v w : List Bool} {f g : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c}
    (hf : f.IsClassOf T) (hg : g.IsClassOf T) : f = g := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  rfl

/-- A framed tangle that is isotopic with free ends to a member of a class is a member of it. -/
theorem isClassOf_of_freeEndIsotopic {v w : List Bool} {f : FramedHom v w} {a c : ℕ}
    {T T' : FramedTangleB a c} (hf : f.IsClassOf T) (hT : T.FreeEndIsotopic T') :
    f.IsClassOf T' := by
  obtain ⟨h, rfl⟩ := hf
  have h' : T'.HasEnds v w := ⟨hT.botWord_eq.symm.trans h.1, hT.topWord_eq.symm.trans h.2⟩
  exact ⟨h', mk_eq_mk_of_freeEndIsotopic h h' hT⟩

/-- A class remembers the numbers of interval and circle components of its members. -/
theorem mk_components {v w : List Bool} {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (h : T.HasEnds v w) (h' : T'.HasEnds v w)
    (e : FramedHom.mk T h = FramedHom.mk T' h') : a = a' ∧ c = c' := by
  have key : ∀ S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w},
      (∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
        T.FreeEndIsotopic T') → (S.1.1, S.1.2.1) = (S'.1.1, S'.1.2.1) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨a, c, T, T', rfl, rfl, -⟩
    rfl
  have := congrArg (Quot.lift
    (fun S : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w} => (S.1.1, S.1.2.1)) key) e
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The members of one class are related by every equivalence relation between framed tangles
with the same numbers of components that contains isotopy with free ends. -/
theorem mk_rel (R : ∀ a c : ℕ, FramedTangleB a c → FramedTangleB a c → Prop)
    (hR : ∀ a c, Equivalence (R a c))
    (hiso : ∀ (a c : ℕ) (T T' : FramedTangleB a c), T.FreeEndIsotopic T' → R a c T T')
    {v w : List Bool} {a c : ℕ} {T T' : FramedTangleB a c} (h : T.HasEnds v w)
    (h' : T'.HasEnds v w) (e : FramedHom.mk T h = FramedHom.mk T' h') : R a c T T' := by
  have key : ∀ S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w},
      Relation.EqvGen (fun S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w} =>
        ∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
          T.FreeEndIsotopic T') S S' →
      ∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
        R a c T T' := by
    intro S S' hSS
    induction hSS with
    | rel S S' h =>
      obtain ⟨a, c, T, T', h₁, h₂, hT⟩ := h
      exact ⟨a, c, T, T', h₁, h₂, hiso a c T T' hT⟩
    | refl S => exact ⟨S.1.1, S.1.2.1, S.1.2.2, S.1.2.2, rfl, rfl, (hR _ _).refl _⟩
    | symm S S' _ ih =>
      obtain ⟨a, c, T, T', h₁, h₂, hT⟩ := ih
      exact ⟨a, c, T', T, h₂, h₁, (hR a c).symm hT⟩
    | trans S S' S'' _ _ ih ih' =>
      obtain ⟨a, c, T, T', h₁, h₂, hT⟩ := ih
      obtain ⟨a', c', T₁, T'', h₃, h₄, hT'⟩ := ih'
      rw [h₂] at h₃
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 h₃
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₃)
      obtain rfl := eq_of_heq h₃
      exact ⟨a, c, T, T'', h₁, h₄, (hR a c).trans hT hT'⟩
  obtain ⟨a', c', T₁, T₂, h₁, h₂, hT⟩ := key _ _ (Quot.eqvGen_exact e)
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  obtain rfl := eq_of_heq h₁
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₂
  exact hT

/-- Two framed tangles with the same numbers of components have the same class exactly when
they are isotopic with free ends: the classes are the isotopy classes. -/
theorem mk_eq_mk_iff {v w : List Bool} {a c : ℕ} {T T' : FramedTangleB a c} (h : T.HasEnds v w)
    (h' : T'.HasEnds v w) : FramedHom.mk T h = FramedHom.mk T' h' ↔ T.FreeEndIsotopic T' :=
  ⟨mk_rel (fun _ _ T T' => T.FreeEndIsotopic T')
      (fun _ _ => FramedTangleB.freeEndIsotopic_equivalence) (fun _ _ _ _ hT => hT) h h',
    mk_eq_mk_of_freeEndIsotopic h h'⟩

/-- **The classes do not see the size of the box.** The vertical strand in the box of height `1`
has the same class as a framed tangle in a box of height `2`, its image under the rescaling
`(x, y, z) ↦ (x, y, 2 z)`: the two have different end points on the top face, and no isotopy with
fixed end points joins them. -/
theorem exists_mk_eq_mk_strands_of_height_two :
    ∃ (T : FramedTangleB 1 0) (h : T.HasEnds [true] [true])
      (h₁ : (FramedTangleB.strands [true]).HasEnds [true] [true]),
      (FramedTangleB.strands [true]).height = 1 ∧ T.height = 2 ∧
      (∀ t, T.arc 0 t = (((FramedTangleB.strands [true]).arc 0 t).1,
        ((FramedTangleB.strands [true]).arc 0 t).2.1,
        2 * ((FramedTangleB.strands [true]).arc 0 t).2.2)) ∧
      FramedHom.mk T h = FramedHom.mk (FramedTangleB.strands [true]) h₁ := by
  have hid : TangleB.IsIncrDiffeo fun x : ℝ => 1 * x :=
    FramedTangleB.isIncrDiffeo_const_mul one_pos
  have htwo : TangleB.IsIncrDiffeo fun x : ℝ => 2 * x :=
    FramedTangleB.isIncrDiffeo_const_mul two_pos
  have hiso : (FramedTangleB.strands [true]).FreeEndIsotopic
      ((FramedTangleB.strands [true]).rescale _ _ hid htwo (mul_zero 1) (mul_zero 2)) :=
    (FramedTangleB.isotopic_rescale _ hid htwo (mul_zero 1) (mul_zero 2)).freeEndIsotopic
  have h : (FramedTangleB.strands [true]).HasEnds [true] [true] :=
    ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩
  have h' : ((FramedTangleB.strands [true]).rescale _ _ hid htwo (mul_zero 1)
      (mul_zero 2)).HasEnds [true] [true] :=
    ⟨hiso.botWord_eq.symm.trans h.1, hiso.topWord_eq.symm.trans h.2⟩
  refine ⟨_, h', h, rfl, ?_, fun t => ?_, (mk_eq_mk_of_freeEndIsotopic h h' hiso).symm⟩
  · show (2 : ℝ) * 1 = 2
    norm_num
  · show ((1 : ℝ) * _, _, (2 : ℝ) * _) = _
    rw [one_mul]

/-- Two members of one class with the same numbers of components are isotopic with free
ends. -/
theorem freeEndIsotopic_of_isClassOf {v w : List Bool} {f : FramedHom v w} {a c : ℕ}
    {T T' : FramedTangleB a c} (hf : f.IsClassOf T) (hf' : f.IsClassOf T') :
    T.FreeEndIsotopic T' := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', e⟩ := hf'
  exact (mk_eq_mk_iff h h').1 e

/-- The members of one class have matching end points: some bijection between their arcs matches
the faces of the end points and their order from left to right on each face. -/
theorem endsMatch_of_isClassOf {v w : List Bool} {f : FramedHom v w} {a c : ℕ}
    {T T' : FramedTangleB a c} (hf : f.IsClassOf T) (hf' : f.IsClassOf T') :
    ∃ σ : Equiv.Perm (Fin a), T.toTangleB.EndsMatch T'.toTangleB σ :=
  (freeEndIsotopic_of_isClassOf hf hf').toTangleB.exists_endsMatch

/-- Two members of one class have the same numbers of interval and circle components. -/
theorem components_of_isClassOf {v w : List Bool} {f : FramedHom v w} {a c a' c' : ℕ}
    {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (hf : f.IsClassOf T)
    (hf' : f.IsClassOf T') : a = a' ∧ c = c' := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', e⟩ := hf'
  exact mk_components h h' e

/-- If there is a class of framed tangles from `v` to `w`, the two words have an even number of
letters altogether: every arc has two ends. -/
theorem even_length_of_framedHom {v w : List Bool} (f : FramedHom v w) :
    Even (v.length + w.length) := by
  obtain ⟨a, c, T, ⟨rfl, rfl⟩, -⟩ := exists_isClassOf f
  exact ⟨a, by have := T.length_topWord_add_length_botWord; omega⟩

/-- There is no class of framed tangles from a one-letter word to the empty word. -/
theorem isEmpty_framedHom_singleton_nil (s : Bool) : IsEmpty (FramedHom [s] []) :=
  ⟨fun f => Nat.not_even_one (by simpa using even_length_of_framedHom f)⟩

/-- A member of a class from the empty word to the empty word has no arcs: it is a framed link
in a box, and these classes are the isotopy classes of framed links. -/
theorem no_arcs_of_isClassOf_nil {f : FramedHom [] []} {a c : ℕ} {T : FramedTangleB a c}
    (h : f.IsClassOf T) : a = 0 := by
  obtain ⟨⟨hb, ht⟩, -⟩ := h
  have hT := T.length_topWord_add_length_botWord
  have hb' : T.toTangleB.botWord.length = 0 := by rw [hb]; rfl
  have ht' : T.toTangleB.topWord.length = 0 := by rw [ht]; rfl
  omega

/-! ### End points and end framings -/

/-- **The classes do not see where the end points lie.** The vertical strand has the same class
as a straight strand that runs from `x = 1/4` on the top line to `x = 3/4` on the bottom line,
both with the blackboard framing: the end points of a class slide along their lines, each
independently of the other, which no rescaling of the box does. -/
theorem exists_mk_eq_mk_strands_slanted :
    ∃ (T : FramedTangleB 1 0) (h : T.HasEnds [true] [true])
      (h₁ : (FramedTangleB.strands [true]).HasEnds [true] [true]),
      (T.arc 0 0).1 = 1 / 4 ∧ (T.arc 0 1).1 = 3 / 4 ∧
      FramedHom.mk T h = FramedHom.mk (FramedTangleB.strands [true]) h₁ := by
  have hx : ∀ s : ℝ, 1 / 2 - Real.smoothTransition s / 4 ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / 2 + Real.smoothTransition s / 4 ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let G : ℝ → FramedTangleB 1 0 := fun s => FramedTangleB.slantedStrand 1 1 one_pos one_pos
    (1 / 2 - Real.smoothTransition s / 4) (1 / 2 + Real.smoothTransition s / 4) (hx s).1 (hx s).2
  have hG : FramedTangleB.IsSmoothFamily G := by
    refine ⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun _ => contDiff_const,
      fun j => j.elim0⟩
    have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff
    simp only [G, FramedTangleB.slantedStrand_toTangle, TangleB.slantedStrand_arc]
    fun_prop
  have h₀ : (FramedTangleB.strands [true]).IsReparam (G 0) := by
    refine FramedTangleB.isReparam_of_eqOn ?_ rfl (fun i t _ => ?_) (fun j => j.elim0)
      (fun i t _ => rfl) (fun j => j.elim0)
    · show max 1 (([true] : List Bool).length : ℝ) = 1
      simp
    · fin_cases i
      simp [G, TangleB.slantedStrand_arc, Real.smoothTransition.zero, FramedTangleB.strands,
        TangleB.strands, TangleB.Curve.strand]
  have hiso : (FramedTangleB.strands [true]).FreeEndIsotopic (G 1) :=
    ⟨_, FramedTangleB.IsRescaling.refl _, G, hG, h₀, FramedTangleB.IsReparam.refl _⟩
  have h : (FramedTangleB.strands [true]).HasEnds [true] [true] :=
    ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩
  have h' : (G 1).HasEnds [true] [true] :=
    ⟨hiso.botWord_eq.symm.trans h.1, hiso.topWord_eq.symm.trans h.2⟩
  refine ⟨G 1, h', h, ?_, ?_, (mk_eq_mk_of_freeEndIsotopic h h' hiso).symm⟩ <;>
    simp [G, TangleB.slantedStrand_arc, Real.smoothTransition.one] <;> norm_num

/-- **With the end points held fixed the classes are the same.** Two framed tangles from `v` to
`w` in boxes of one size with the same end points have the same class exactly when they are
isotopic with fixed end points and fixed framing there. -/
theorem mk_eq_mk_iff_fixedEndIsotopic {v w : List Bool} {a c : ℕ} {T T' : FramedTangleB a c}
    (h : T.HasEnds v w) (h' : T'.HasEnds v w) (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (he : Set.range T.toTangleB.endPoint = Set.range T'.toTangleB.endPoint) :
    FramedHom.mk T h = FramedHom.mk T' h' ↔ T.FixedEndIsotopic T' :=
  ⟨fun e => ((mk_eq_mk_iff h h').1 e).fixedEndIsotopic_of_endPoints_eq hw hh he,
    fun e => (mk_eq_mk_iff h h').2 e.isotopic.freeEndIsotopic⟩

/-- **The end vector `(1, 0, 0)`.** A framing with this vector at the end points, along a tangle
from `v` to `w` that meets the faces transversally, determines exactly one class from `v` to
`w`, that of the framed tangles obtained from it by a quarter turn near the two faces. -/
theorem existsUnique_isClassOf_isQuarterTurnOf {v w : List Bool} {a c : ℕ} {T : TangleB a c}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hT : T.IsFraming (1, 0, 0) ν μ)
    (ht : T.HasTransversalEnds) (hv : T.botWord = v) (hw : T.topWord = w) :
    ∃! f : FramedHom v w, ∃ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ ∧ f.IsClassOf G := by
  obtain ⟨G, hG⟩ := hT.exists_isQuarterTurnOf ht
  subst hv hw
  refine ⟨FramedHom.mk G hG.hasEnds, ⟨G, hG, hG.hasEnds, rfl⟩, ?_⟩
  rintro f ⟨G', hG', hf⟩
  exact eq_of_isClassOf (hf.of_isQuarterTurnOf hT hG' hG) ⟨hG.hasEnds, rfl⟩

/-- Every class from `v` to `w` is the one determined by some framing with the end vector
`(1, 0, 0)` of a tangle from `v` to `w`: the two normalisations give the same morphisms. -/
theorem exists_isFraming_isClassOf {v w : List Bool} (f : FramedHom v w) :
    ∃ (a c : ℕ) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
      (G : FramedTangleB a c), T.IsFraming (1, 0, 0) ν μ ∧ G.IsQuarterTurnOf T ν μ ∧
        f.IsClassOf G := by
  obtain ⟨a, c, T, ν, μ, G, h₁, -, h₂, h₃⟩ := FramedHom.exists_isClassOf_isQuarterTurnOf f
  exact ⟨a, c, T, ν, μ, G, h₁, h₂, h₃⟩

/-- Isotopic framings with the end vector `(1, 0, 0)` determine one class: the quarter turns at
the two ends of a smooth family of such framings are members of the same class. -/
theorem eq_of_isFraming_family {v w : List Bool} {a c : ℕ} {F : ℝ → TangleB a c}
    (hF : TangleB.IsSmoothFamily F) {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).HasTransversalEnds) {G₀ G₁ : FramedTangleB a c}
    (h₀ : G₀.IsQuarterTurnOf (F 0) (ν 0) (μ 0)) (h₁ : G₁.IsQuarterTurnOf (F 1) (ν 1) (μ 1))
    {f g : FramedHom v w} (hf : f.IsClassOf G₀) (hg : g.IsClassOf G₁) : f = g :=
  FramedHom.eq_of_isQuarterTurnOf_family hF hν hμ hfr ht h₀ h₁ hf hg

/-- The framed tangles of many authors, with `a` interval and `c` circle components: the framing
vector at the end points is `(1, 0, 0)`, and these are the points `(i, 0, 0)`, `i = 1, …, m`, below
and `(j, 0, 1)`, `j = 1, …, n`, above, for a word `v` of length `m` below and a word `w` of length
`n` above. -/
def StandardTangle (v w : List Bool) (a c : ℕ) : Type :=
  {X : Checks.EndVector.EndFramed (1, 0, 0) a c // (X.tangle.botWord = v ∧ X.tangle.topWord = w) ∧
    X.tangle.width = max (v.length : ℝ) w.length + 1 ∧ X.tangle.height = 1 ∧
    Set.range X.tangle.endPoint =
      (fun i : ℕ => ((i : ℝ), (0 : ℝ), (0 : ℝ))) '' Set.Icc 1 v.length ∪
        (fun j : ℕ => ((j : ℝ), (0 : ℝ), (1 : ℝ))) '' Set.Icc 1 w.length}

/-- The classes of these framed tangles up to isotopies that move neither the end points nor the
framing vectors there. -/
def StandardHom (v w : List Bool) : Type :=
  Quot fun S S' : Σ a c : ℕ, StandardTangle v w a c => ∃ (a c : ℕ) (X Y : StandardTangle v w a c),
    S = ⟨a, c, X⟩ ∧ S' = ⟨a, c, Y⟩ ∧ X.1.IsFixedEndIsotopic Y.1

/-- **The end vector `(1, 0, 0)` at fixed end points gives the same morphisms.** There is exactly
one map from the classes of the framed tangles with this vector at the standard end points to the
classes from `v` to `w` that carries the class of a tangle to the class of each of its quarter
turns, and this map is bijective. -/
theorem exists_bijective_standardHom (v w : List Bool) :
    ∃ f : StandardHom v w → FramedHom v w, Function.Bijective f ∧
      ∀ g : StandardHom v w → FramedHom v w, g = f ↔
        ∀ (a c : ℕ) (X : StandardTangle v w a c) (G : FramedTangleB a c),
          G.IsQuarterTurnOf X.1.tangle X.1.arcFrame X.1.circleFrame →
            (g (Quot.mk _ ⟨a, c, X⟩)).IsClassOf G := by
  have hends : ∀ {a c : ℕ} (X : StandardTangle v w a c),
      (Checks.EndVector.quarterTurn a c X.1).HasEnds v w := fun X => by
    obtain ⟨h1, h2⟩ := Checks.EndVector.hasEnds_quarterTurn X.1
    exact ⟨h1.trans X.2.1.1, h2.trans X.2.1.2⟩
  let f : StandardHom v w → FramedHom v w :=
    Quot.lift (fun S => FramedHom.mk (Checks.EndVector.quarterTurn _ _ S.2.2.1) (hends S.2.2)) (by
      rintro _ _ ⟨a, c, X, Y, rfl, rfl, h⟩
      exact mk_eq_mk_of_freeEndIsotopic _ _
        (Checks.EndVector.isFixedEndIsotopic_iff.1 h).isotopic.freeEndIsotopic)
  have hf : ∀ (a c : ℕ) (X : StandardTangle v w a c) (G : FramedTangleB a c),
      G.IsQuarterTurnOf X.1.tangle X.1.arcFrame X.1.circleFrame →
        (f (Quot.mk _ ⟨a, c, X⟩)).IsClassOf G := fun a c X G hG =>
    (isClassOf_mk _ (hends X)).of_freeEndIsotopic
      (Checks.EndVector.fixedEndIsotopic_quarterTurn X.1 hG).symm.isotopic.freeEndIsotopic
  refine ⟨f, ⟨fun q q' h => ?_, fun g => ?_⟩, fun g => ⟨fun h => h ▸ hf, fun hg => ?_⟩⟩
  · obtain ⟨⟨a, c, X⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨⟨a', c', Y⟩, rfl⟩ := Quot.exists_rep q'
    obtain ⟨rfl, rfl⟩ := mk_components _ _ h
    refine Quot.sound ⟨a, c, X, Y, rfl, rfl, Checks.EndVector.isFixedEndIsotopic_iff.2
      ((mk_eq_mk_iff_fixedEndIsotopic (hends X) (hends Y) (X.2.2.1.trans Y.2.2.1.symm)
        (X.2.2.2.1.trans Y.2.2.2.1.symm) ?_).1 h)⟩
    rw [Checks.EndVector.endPoint_quarterTurn, Checks.EndVector.endPoint_quarterTurn]
    exact X.2.2.2.2.trans Y.2.2.2.2.symm
  · obtain ⟨a, c, G, ⟨hb, ht⟩, rfl⟩ := exists_isClassOf g
    obtain ⟨S, hS, h1, h2, h3⟩ := Checks.EndVector.exists_freeEndIsotopic_hasIntegerEnds G
    obtain ⟨X, rfl⟩ := (Checks.EndVector.quarterTurn a c).surjective S
    obtain ⟨hb', ht'⟩ := Checks.EndVector.hasEnds_quarterTurn X
    rw [Checks.EndVector.endPoint_quarterTurn] at h3
    rw [hb, ht] at h1 h3
    exact ⟨Quot.mk _ ⟨a, c, X, ⟨hb'.symm.trans (hS.botWord_eq.symm.trans hb),
      ht'.symm.trans (hS.topWord_eq.symm.trans ht)⟩, h1, h2, h3⟩,
      (mk_eq_mk_of_freeEndIsotopic _ _ hS).symm⟩
  · funext q
    obtain ⟨⟨a, c, X⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨Y, G, hXY, hG⟩ := Checks.EndVector.exists_isFixedEndIsotopic_isQuarterTurnOf X.1
    have hT := hXY.tangle
    obtain ⟨⟨hb, ht⟩, hw, hh, hr⟩ := X.2
    let Y' : StandardTangle v w a c := ⟨Y, ⟨hT.botWord_eq.symm.trans hb,
      hT.topWord_eq.symm.trans ht⟩, hT.width_eq.symm.trans hw,
      hT.height_eq.symm.trans hh, hT.range_endPoint_eq.symm.trans hr⟩
    have e : (Quot.mk _ ⟨a, c, X⟩ : StandardHom v w) = Quot.mk _ ⟨a, c, Y'⟩ :=
      Quot.sound ⟨a, c, X, Y', rfl, rfl, hXY⟩
    rw [e]
    exact eq_of_isClassOf (hg a c Y' G hG) (hf a c Y' G hG)

/-! ### The classes of the elementary framed tangles -/

/-- The vertical strands on a word `v` go from `v` to `v`. -/
theorem strands_hasEnds (v : List Bool) : (FramedTangleB.strands v).HasEnds v v :=
  ⟨TangleB.strands_botWord v, TangleB.strands_topWord v⟩

/-- The crossing that is the braiding of the letters `s` and `t` goes from `[s, t]` to
`[t, s]`. -/
theorem crossing_hasEnds (pos s t : Bool) :
    (FramedTangleB.crossing pos (!s) (!t)).HasEnds [s, t] [t, s] :=
  ⟨(TangleB.crossing_botWord pos (!s) (!t)).trans (by simp),
    (TangleB.crossing_topWord pos (!s) (!t)).trans (by simp)⟩

/-- A twisted strand goes from the word `[true]` to itself. -/
theorem twist_hasEnds (n : ℤ) : (FramedTangleB.twist n).HasEnds [true] [true] :=
  ⟨TangleB.strands_botWord [true], TangleB.strands_topWord [true]⟩

/-- The cup directed by `s` goes from the empty word to the word `[s, !s]`. -/
theorem cup_hasEnds (s : Bool) : (FramedTangleB.cup s).HasEnds [] [s, !s] :=
  ⟨TangleB.cup_botWord s, TangleB.cup_topWord s⟩

/-- The cap directed by `s` goes from the word `[!s, s]` to the empty word. -/
theorem cap_hasEnds (s : Bool) : (FramedTangleB.cap s).HasEnds [!s, s] [] :=
  ⟨TangleB.cap_botWord s, TangleB.cap_topWord s⟩

/-- The round circle goes from the empty word to itself. -/
theorem ring_hasEnds : FramedTangleB.ring.HasEnds [] [] :=
  ⟨FramedTangleB.ring_botWord, FramedTangleB.ring_topWord⟩

/-- The vertical strands on a word `v` have a class from `v` to `v`. -/
theorem exists_isClassOf_strands (v : List Bool) :
    ∃ f : FramedHom v v, f.IsClassOf (FramedTangleB.strands v) :=
  ⟨FramedHom.mk _ (strands_hasEnds v), isClassOf_mk _ _⟩

/-- The crossing that is the braiding of the letters `s` and `t` has a class from the word
`[s, t]` to the word `[t, s]`. -/
theorem exists_isClassOf_crossing (s t : Bool) :
    ∃ f : FramedHom [s, t] [t, s], f.IsClassOf (FramedTangleB.crossing true (!s) (!t)) :=
  ⟨FramedHom.mk _ (crossing_hasEnds true s t), isClassOf_mk _ _⟩

/-- The twisted strands have classes from the word `[true]` to itself. -/
theorem exists_isClassOf_twist (n : ℤ) :
    ∃ f : FramedHom [true] [true], f.IsClassOf (FramedTangleB.twist n) :=
  ⟨FramedHom.mk _ (twist_hasEnds n), isClassOf_mk _ _⟩

/-- The cup that is the coevaluation of the letter `s` has a class from the empty word to the
word `[s, !s]`. -/
theorem exists_isClassOf_cup (s : Bool) :
    ∃ f : FramedHom [] [s, !s], f.IsClassOf (FramedTangleB.cup s) :=
  ⟨FramedHom.mk _ (cup_hasEnds s), isClassOf_mk _ _⟩

/-- The cap that is the evaluation of the letter `s` has a class from the word `[!s, s]` to the
empty word. -/
theorem exists_isClassOf_cap (s : Bool) :
    ∃ f : FramedHom [!s, s] [], f.IsClassOf (FramedTangleB.cap s) :=
  ⟨FramedHom.mk _ (cap_hasEnds s), isClassOf_mk _ _⟩

/-- A cup is a member of no class from a two-letter word to the empty word: its end points are
on the top line. -/
theorem not_isClassOf_cup (s t u : Bool) (f : FramedHom [t, u] []) :
    ¬ f.IsClassOf (FramedTangleB.cup s) := fun h => by
  have h1 := (isClassOf_words h).1
  have h2 : (FramedTangleB.cup s).botWord = [] := TangleB.cup_botWord s
  rw [h2] at h1
  simp at h1

/-- The end points of a crossing do not match those of two parallel strands: the strands of a
crossing exchange their order between the bottom line and the top line. -/
theorem not_endsMatch_crossing_strands (pos up₀ up₁ s t : Bool) (σ : Equiv.Perm (Fin 2)) :
    ¬ (TangleB.crossing pos up₀ up₁).EndsMatch (TangleB.strands [s, t]) σ := by
  intro h
  have hbot := h.2 (0, !up₀) (1, !up₁)
    (by rw [TangleB.crossing_isTopEnd, TangleB.crossing_isTopEnd]; cases up₀ <;> cases up₁ <;> simp)
    (by rw [TangleB.crossing_endPoint_zero, TangleB.crossing_endPoint_one]
        cases up₀ <;> cases up₁ <;> norm_num)
  have htop := h.2 (1, up₁) (0, up₀)
    (by rw [TangleB.crossing_isTopEnd, TangleB.crossing_isTopEnd]; simp)
    (by rw [TangleB.crossing_endPoint_zero, TangleB.crossing_endPoint_one]; norm_num)
  rw [TangleB.strands_endPoint, TangleB.strands_endPoint] at hbot htop
  have h1 : ((σ 0 : Fin 2) : ℕ) < ((σ 1 : Fin 2) : ℕ) := by
    have : (1 / 2 + (((σ 0 : Fin 2) : ℕ) : ℝ)) < 1 / 2 + (((σ 1 : Fin 2) : ℕ) : ℝ) := hbot
    exact_mod_cast (add_lt_add_iff_left _).1 this
  have h2 : ((σ 1 : Fin 2) : ℕ) < ((σ 0 : Fin 2) : ℕ) := by
    have : (1 / 2 + (((σ 1 : Fin 2) : ℕ) : ℝ)) < 1 / 2 + (((σ 0 : Fin 2) : ℕ) : ℝ) := htop
    exact_mod_cast (add_lt_add_iff_left _).1 this
  exact lt_asymm h1 h2

/-- The class of a crossing of two strands of the same sign is not the class of two parallel
strands: no isotopy with free ends undoes a crossing. -/
theorem crossing_ne_strands (pos s : Bool) (f : FramedHom [s, s] [s, s])
    (h : f.IsClassOf (FramedTangleB.crossing pos (!s) (!s))) :
    ¬ f.IsClassOf (FramedTangleB.strands [s, s]) := fun h' => by
  obtain ⟨σ, hσ⟩ := endsMatch_of_isClassOf h h'
  exact not_endsMatch_crossing_strands pos (!s) (!s) s s σ hσ

/-- The round circle has a class from the empty word to itself, and this class is not the class
of the empty tangle. -/
theorem ring_ne_empty :
    ∃ f : FramedHom [] [], f.IsClassOf FramedTangleB.ring ∧
      ¬ f.IsClassOf (FramedTangleB.strands []) := by
  refine ⟨FramedHom.mk _ ring_hasEnds, isClassOf_mk _ _, fun h => ?_⟩
  have := (components_of_isClassOf (isClassOf_mk _ ring_hasEnds) h).2
  revert this
  decide

/-! ### Composites and tensor products of classes -/

/-- The framing of a framed tangle with the blackboard framing consists of the pairs of a point
of its image and the vector `(0, -1, 0)`. -/
theorem framing_of_isBlackboard {a c : ℕ} (T : FramedTangleB a c) (hT : T.IsBlackboard) :
    T.framing = (fun p : ℝ × ℝ × ℝ => (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))) '' T.carrier :=
  FramedTangleB.pairs_eq_of_isBlackboard T hT

/-- For framed tangles with the blackboard framing, a product of framed tangles is a product of
the underlying tangles and nothing more. -/
theorem isProduct_iff_of_isBlackboard {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (h₁ : T₁.IsBlackboard)
    (h₂ : T₂.IsBlackboard) (h : T.IsBlackboard) :
    T₁.IsProduct T₂ T ↔ T₁.toTangleB.IsProduct T₂.toTangleB T.toTangleB := by
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, ?_⟩⟩
  rw [framing_of_isBlackboard T h, framing_of_isBlackboard T₁ h₁, framing_of_isBlackboard T₂ h₂,
    hp.carrier_eq, Set.image_union, Set.image_image, Set.image_image]

/-- For framed tangles with the blackboard framing, a tensor product of framed tangles is a
tensor product of the underlying tangles and nothing more. -/
theorem isTensor_iff_of_isBlackboard {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁}
    {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c} (h₁ : T₁.IsBlackboard)
    (h₂ : T₂.IsBlackboard) (h : T.IsBlackboard) :
    T₁.IsTensor T₂ T ↔ T₁.toTangleB.IsTensor T₂.toTangleB T.toTangleB := by
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, ?_⟩⟩
  rw [framing_of_isBlackboard T h, framing_of_isBlackboard T₁ h₁, framing_of_isBlackboard T₂ h₂,
    hp.carrier_eq, Set.image_union, Set.image_image, Set.image_image]

/-- The round circle is a composite of a cup and a cap: the class of the lower half circle, from
the empty word to `[true, false]`, followed by the class of the upper half circle, from
`[true, false]` to the empty word, has the class of the round circle as a composite. -/
theorem isComp_halfCup_halfCap :
    ∃ (f : FramedHom [] [true, false]) (g : FramedHom [true, false] []) (h : FramedHom [] []),
      f.IsClassOf FramedTangleB.halfCup ∧ g.IsClassOf FramedTangleB.halfCap ∧
        h.IsClassOf FramedTangleB.ring ∧ f.IsComp g h :=
  have hcup : FramedTangleB.halfCup.HasEnds [] [true, false] :=
    ⟨FramedTangleB.halfCup_botWord, FramedTangleB.halfCup_topWord⟩
  have hcap : FramedTangleB.halfCap.HasEnds [true, false] [] :=
    ⟨FramedTangleB.halfCap_botWord, FramedTangleB.halfCap_topWord⟩
  ⟨FramedHom.mk _ hcup, FramedHom.mk _ hcap, FramedHom.mk _ ring_hasEnds, isClassOf_mk _ _,
    isClassOf_mk _ _, isClassOf_mk _ _, _, _, _, _, _, _, FramedTangleB.halfCup,
    FramedTangleB.halfCap, FramedTangleB.ring, isClassOf_mk _ _, isClassOf_mk _ _,
    isClassOf_mk _ _,
    (isProduct_iff_of_isBlackboard FramedTangleB.halfCap_isBlackboard
      FramedTangleB.halfCup_isBlackboard FramedTangleB.ring_isBlackboard).2
      FramedTangleB.isProduct_toTangle_halfCap_halfCup⟩

/-- A composite of a class from the empty word to a non-empty word `v` with a class from `v` to
the empty word is never the class of the empty tangle: the members of the first class are still
there. -/
theorem not_isClassOf_strands_nil_of_isComp {v : List Bool} (hv : v ≠ []) {f : FramedHom [] v}
    {g : FramedHom v []} {h : FramedHom [] []} (hfg : f.IsComp g h) :
    ¬ h.IsClassOf (FramedTangleB.strands []) := by
  intro hE
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, hP⟩ := hfg
  obtain ⟨rfl, rfl⟩ := components_of_isClassOf hU hE
  have hUc : U.carrier = ∅ := by
    ext p
    constructor
    · rintro (hp | hp)
      · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
        exact i.elim0
      · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hp
        exact j.elim0
    · intro hp
      exact absurd hp (Set.notMem_empty _)
  have ha : 0 < a₁ := by
    have h1 := S.toTangleB.length_topWord_add_length_botWord
    have h2 : 0 < S.toTangleB.topWord.length :=
      List.length_pos_of_ne_nil (by rw [(isClassOf_words hS).2]; exact hv)
    omega
  have hmem : S.arc ⟨0, ha⟩ 0 ∈ U.carrier := by
    rw [hP.1.carrier_eq]
    exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨⟨0, ha⟩, 0, by simp, rfl⟩))
  rw [hUc] at hmem
  exact hmem

/-- Two vertical strands side by side are the vertical strands of the two-letter word. -/
theorem isTensor_toTangle_strands (s t : Bool) :
    (TangleB.strands [s]).IsTensor (TangleB.strands [t]) (TangleB.strands [s, t]) := by
  have e : TangleB.tensor (TangleB.strands [s]) (TangleB.strands [t]) rfl =
      TangleB.strands [s, t] := by
    refine TangleB.ext_of ?_ rfl ?_ fun j => j.elim0
    · change max (1 : ℝ) (([s] : List Bool).length : ℝ) + max 1 (([t] : List Bool).length : ℝ) =
        max 1 (([s, t] : List Bool).length : ℝ)
      norm_num
    · intro i x
      fin_cases i
      · change TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s x =
          TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 s x
        rfl
      · change TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 t x +
            (max (1 : ℝ) (([s] : List Bool).length : ℝ), 0, 0) =
          TangleB.Curve.strand (1 / 2 + ((1 : ℕ) : ℝ)) 1 t x
        simp [TangleB.Curve.strand]
  rw [← e]
  exact TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.strands [t]) rfl

/-- The framed strands carry the blackboard framing. -/
theorem strands_isBlackboard (v : List Bool) : (FramedTangleB.strands v).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The identity class of a two-letter word is a tensor product of the identity classes of its
letters: two framed strands side by side. -/
theorem isTensor_strands (s t : Bool) :
    ∃ (f : FramedHom [s] [s]) (g : FramedHom [t] [t]) (h : FramedHom [s, t] [s, t]),
      f.IsClassOf (FramedTangleB.strands [s]) ∧ g.IsClassOf (FramedTangleB.strands [t]) ∧
        h.IsClassOf (FramedTangleB.strands [s, t]) ∧ f.IsTensor g h :=
  ⟨FramedHom.mk _ (strands_hasEnds [s]), FramedHom.mk _ (strands_hasEnds [t]),
    FramedHom.mk _ (strands_hasEnds [s, t]), isClassOf_mk _ _, isClassOf_mk _ _,
    isClassOf_mk _ _, _, _, _, _, _, _, FramedTangleB.strands [s], FramedTangleB.strands [t],
    FramedTangleB.strands [s, t], isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_mk _ _,
    (isTensor_iff_of_isBlackboard (strands_isBlackboard _) (strands_isBlackboard _)
      (strands_isBlackboard _)).2 (isTensor_toTangle_strands s t)⟩

/-- Vertical strands are a right identity for the product of framed tangles: every product of a
framed tangle `T`, with any framing, and the framed strands of a word below it is isotopic to
`T`. -/
theorem isotopic_of_isProduct_strands_right {a c : ℕ} {w : List Bool} {T P : FramedTangleB a c}
    (h : T.IsProduct (FramedTangleB.strands w) P) : P.IsotopicB T :=
  FramedTangleB.isotopic_of_isProduct_vertical_right h.1 (TangleB.strands_vertical w)
    (strands_isBlackboard w) h.2

/-- Vertical strands are a left identity for the product of framed tangles: every product of
the framed strands of a word and a framed tangle `T` below them, with any framing, is isotopic
to `T`. -/
theorem isotopic_of_isProduct_strands_left {a c : ℕ} {w : List Bool} {T P : FramedTangleB a c}
    (h : (FramedTangleB.strands w).IsProduct T P) : P.IsotopicB T :=
  FramedTangleB.isotopic_of_isProduct_vertical_left h.1 (TangleB.strands_vertical w)
    (strands_isBlackboard w) h.2

/-- The identity law for composites of classes, for a member that has a product with the
strands: if a member `T` of a class `g` from `v` to `w` has a product with the framed strands of
`v` below it, the class of these strands followed by `g` has `g` as a composite, and if the
framed strands of `w` have a product with `T` below them, `g` followed by the class of these
strands has `g` as a composite. -/
theorem isComp_strands_of_isProduct {v w : List Bool} {a c : ℕ} {T P : FramedTangleB a c}
    {g : FramedHom v w} (hg : g.IsClassOf T) :
    (T.IsProduct (FramedTangleB.strands v) P →
      ∃ f : FramedHom v v, f.IsClassOf (FramedTangleB.strands v) ∧ f.IsComp g g) ∧
    ((FramedTangleB.strands w).IsProduct T P →
      ∃ f : FramedHom w w, f.IsClassOf (FramedTangleB.strands w) ∧ g.IsComp f g) :=
  ⟨fun h => ⟨FramedHom.mk _ (strands_hasEnds v), isClassOf_mk _ _, _, _, _, _, _, _, _, _, P,
      isClassOf_mk _ _, hg, isClassOf_of_freeEndIsotopic hg
        (isotopic_of_isProduct_strands_right h).freeEndIsotopic.symm, h⟩,
    fun h => ⟨FramedHom.mk _ (strands_hasEnds w), isClassOf_mk _ _, _, _, _, _, _, _, _, _, P,
      hg, isClassOf_mk _ _, isClassOf_of_freeEndIsotopic hg
        (isotopic_of_isProduct_strands_left h).freeEndIsotopic.symm, h⟩⟩

/-- The second Reidemeister move for classes: a crossing of two upward strands followed by the
opposite crossing is a composite whose class is the class of two vertical strands. The product
is the tangle `TangleB.doubleCrossing` with the blackboard framing, which is isotopic to the two
strands through framed tangles. -/
theorem isComp_crossing_crossing (pos : Bool) :
    ∃ f g h : FramedHom [false, false] [false, false],
      f.IsClassOf (FramedTangleB.crossing (!pos) true true) ∧
        g.IsClassOf (FramedTangleB.crossing pos true true) ∧
          h.IsClassOf (FramedTangleB.strands [false, false]) ∧ f.IsComp g h := by
  have hP : (FramedTangleB.crossing pos true true).IsProduct
      (FramedTangleB.crossing (!pos) true true) (FramedTangleB.doubleCrossing pos) :=
    (isProduct_iff_of_isBlackboard ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (FramedTangleB.doubleCrossing_isBlackboard pos)).2
      (TangleB.isProduct_doubleCrossing pos)
  have hU : (FramedTangleB.doubleCrossing pos).HasEnds [false, false] [false, false] :=
    ⟨hP.1.botWord_eq.trans (crossing_hasEnds (!pos) false false).1,
      hP.1.topWord_eq.trans (crossing_hasEnds pos false false).2⟩
  have hiso : (FramedTangleB.doubleCrossing pos).FreeEndIsotopic
      (FramedTangleB.strands [false, false]) :=
    (FramedTangleB.isotopic_doubleCrossing pos (strands_isBlackboard _) rfl).freeEndIsotopic
  exact ⟨FramedHom.mk _ (crossing_hasEnds (!pos) false false),
    FramedHom.mk _ (crossing_hasEnds pos false false), FramedHom.mk _ hU, isClassOf_mk _ _,
    isClassOf_mk _ _, isClassOf_of_freeEndIsotopic (isClassOf_mk _ _) hiso, _, _, _, _, _, _,
    _, _, _, isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_mk _ _, hP⟩

/-- The crossing in which the strand from the bottom left passes in front and the opposite
crossing with the same directions are never members of one class: the linking number of the two
arcs, closed up outside the box, tells them apart. -/
theorem not_isClassOf_crossing_pos_and_neg (up₀ up₁ : Bool) {v w : List Bool}
    (f : FramedHom v w) (h : f.IsClassOf (FramedTangleB.crossing true up₀ up₁)) :
    ¬ f.IsClassOf (FramedTangleB.crossing false up₀ up₁) := fun h' => by
  have hiso : (TangleB.crossing true up₀ up₁).FreeEndIsotopic (TangleB.crossing false up₀ up₁) :=
    (freeEndIsotopic_of_isClassOf h h').toTangleB
  obtain ⟨T₁, ⟨f, g, hf, hg, -, -, hg0, -, ha, hc⟩, F, hF, h0, h1⟩ := hiso
  obtain ⟨σ, τ, hσ, -⟩ :=
    TangleB.exists_perm_arcLinking_eq_of_rescale hf hg hg0 ha hc h0 hF.2.1 hF.2.2.1 hF.2.2.2 h1
  exact TangleB.arcArcLinking_crossing_ne up₀ up₁ σ (hσ 0 1 (by decide))

/-- A crossing and two parallel strands are never members of one class, whatever its words. -/
theorem not_isClassOf_crossing_and_strands (pos up₀ up₁ s t : Bool) {v w : List Bool}
    (f : FramedHom v w) (h : f.IsClassOf (FramedTangleB.crossing pos up₀ up₁)) :
    ¬ f.IsClassOf (FramedTangleB.strands [s, t]) := fun h' => by
  obtain ⟨σ, hσ⟩ := endsMatch_of_isClassOf h h'
  exact not_endsMatch_crossing_strands pos up₀ up₁ s t σ hσ

/-- The first Reidemeister move for classes: the full turn is the positive curl. Let `i` and `j`
be the classes of the strands directed downwards and upwards, `η` the class of the cup, `ε` the
class of the cap and `β` the class of the positive crossing, with the directions that make a
curl of them. Then there are a tensor product `f` of `i` and `η`, a tensor product `g` of `β` and
`j` and a tensor product `h` of `i` and `ε` such that `f` followed by `g` followed by `h` has
the class of the strand with one full right-handed turn as a composite: the product is the curl
`FramedTangleB.posCurl` with the blackboard framing, which is isotopic to `twist 1`. -/
theorem isComp_curl_twist {v₁ w₁ v₂ w₂ v₃ w₃ v₄ w₄ v₅ w₅ : List Bool} {i : FramedHom v₁ w₁}
    {j : FramedHom v₂ w₂} {η : FramedHom v₃ w₃} {ε : FramedHom v₄ w₄} {β : FramedHom v₅ w₅}
    (hi : i.IsClassOf (FramedTangleB.strands [true]))
    (hj : j.IsClassOf (FramedTangleB.strands [false])) (hη : η.IsClassOf (FramedTangleB.cup true))
    (hε : ε.IsClassOf (FramedTangleB.cap false))
    (hβ : β.IsClassOf (FramedTangleB.crossing true false false)) :
    ∃ (f : FramedHom [true] [true, true, false])
      (g : FramedHom [true, true, false] [true, true, false])
      (h : FramedHom [true, true, false] [true]) (m : FramedHom [true] [true, true, false])
      (t : FramedHom [true] [true]),
      i.IsTensor η f ∧ β.IsTensor j g ∧ i.IsTensor ε h ∧ f.IsComp g m ∧ m.IsComp h t ∧
        t.IsClassOf (FramedTangleB.twist 1) := by
  have bS := strands_isBlackboard
  have bK : (FramedTangleB.cap false).IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  have bU : (FramedTangleB.cup true).IsBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  have bX : (FramedTangleB.crossing true false false).IsBlackboard :=
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  have bA := FramedTangleB.tensor_isBlackboard (bS [true]) bK rfl
  have bB := FramedTangleB.tensor_isBlackboard bX (bS [false]) rfl
  have bC := FramedTangleB.tensor_isBlackboard (bS [true]) bU rfl
  have tA := (isTensor_iff_of_isBlackboard (bS [true]) bK bA).2
    (TangleB.isTensor_tensor (TangleB.strands [true]) (TangleB.cap false) rfl)
  have tB := (isTensor_iff_of_isBlackboard bX (bS [false]) bB).2
    (TangleB.isTensor_tensor (TangleB.crossing true false false) (TangleB.strands [false]) rfl)
  have tC := (isTensor_iff_of_isBlackboard (bS [true]) bU bC).2
    (TangleB.isTensor_tensor (TangleB.strands [true]) (TangleB.cup true) rfl)
  have pP := (isProduct_iff_of_isBlackboard bB bC FramedTangleB.posCurlBase_isBlackboard).2
    (TangleB.isProduct_posCurlBase tB.1 tC.1)
  have pQ := (isProduct_iff_of_isBlackboard bA FramedTangleB.posCurlBase_isBlackboard
    FramedTangleB.posCurl_isBlackboard).2 (TangleB.isProduct_posCurl tA.1)
  have wX : (FramedTangleB.crossing true false false).HasEnds [true, true] [true, true] :=
    crossing_hasEnds true true true
  have wA : (FramedTangleB.tensor (FramedTangleB.strands [true]) (FramedTangleB.cap false)
      rfl).HasEnds [true, true, false] [true] :=
    ⟨tA.1.botWord_eq.trans (by rw [(strands_hasEnds [true]).1, (cap_hasEnds false).1]; rfl),
      tA.1.topWord_eq.trans (by rw [(strands_hasEnds [true]).2, (cap_hasEnds false).2]; rfl)⟩
  have wB : (FramedTangleB.tensor (FramedTangleB.crossing true false false)
      (FramedTangleB.strands [false]) rfl).HasEnds [true, true, false] [true, true, false] :=
    ⟨tB.1.botWord_eq.trans (by rw [wX.1, (strands_hasEnds [false]).1]; rfl),
      tB.1.topWord_eq.trans (by rw [wX.2, (strands_hasEnds [false]).2]; rfl)⟩
  have wC : (FramedTangleB.tensor (FramedTangleB.strands [true]) (FramedTangleB.cup true)
      rfl).HasEnds [true] [true, true, false] :=
    ⟨tC.1.botWord_eq.trans (by rw [(strands_hasEnds [true]).1, (cup_hasEnds true).1]; rfl),
      tC.1.topWord_eq.trans (by rw [(strands_hasEnds [true]).2, (cup_hasEnds true).2]; rfl)⟩
  have wP : FramedTangleB.posCurlBase.HasEnds [true] [true, true, false] :=
    ⟨pP.1.botWord_eq.trans wC.1, pP.1.topWord_eq.trans wB.2⟩
  have wQ : FramedTangleB.posCurl.HasEnds [true] [true] :=
    ⟨pQ.1.botWord_eq.trans wP.1, pQ.1.topWord_eq.trans wA.2⟩
  exact ⟨FramedHom.mk _ wC, FramedHom.mk _ wB, FramedHom.mk _ wA, FramedHom.mk _ wP,
    FramedHom.mk _ wQ, ⟨_, _, _, _, _, _, _, _, _, hi, hη, isClassOf_mk _ _, tC⟩,
    ⟨_, _, _, _, _, _, _, _, _, hβ, hj, isClassOf_mk _ _, tB⟩,
    ⟨_, _, _, _, _, _, _, _, _, hi, hε, isClassOf_mk _ _, tA⟩,
    ⟨_, _, _, _, _, _, _, _, _, isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_mk _ _, pP⟩,
    ⟨_, _, _, _, _, _, _, _, _, isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_mk _ _, pQ⟩,
    isClassOf_of_freeEndIsotopic (isClassOf_mk _ wQ)
      (FramedTangleB.freeEndIsotopic_posCurl rfl fun _ _ => rfl)⟩

/-- Turns of the framing add up under composition: the class of the strand with `n` full turns
followed by the class of the strand with `m` full turns has the class of the strand with
`m + n` full turns as a composite. The product is a strand of height `2` whose framing is not
the blackboard framing. -/
theorem isComp_twist_twist (m n : ℤ) :
    ∃ f g h : FramedHom [true] [true], f.IsClassOf (FramedTangleB.twist n) ∧
      g.IsClassOf (FramedTangleB.twist m) ∧ h.IsClassOf (FramedTangleB.twist (m + n)) ∧
      f.IsComp g h := by
  have hP : (FramedTangleB.twist m).IsProduct (FramedTangleB.twist n)
      (FramedTangleB.twistTwist m n) :=
    ⟨FramedTangleB.isProduct_toTangle_twistTwist m n,
      FramedTangleB.pairs_twistTwist m n rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)⟩
  have hU : (FramedTangleB.twistTwist m n).HasEnds [true] [true] :=
    ⟨hP.1.botWord_eq.trans (twist_hasEnds n).1, hP.1.topWord_eq.trans (twist_hasEnds m).2⟩
  exact ⟨FramedHom.mk _ (twist_hasEnds n), FramedHom.mk _ (twist_hasEnds m), FramedHom.mk _ hU,
    isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_of_freeEndIsotopic (isClassOf_mk _ _)
      (FramedTangleB.twistTwist_freeEndIsotopic m n rfl fun _ _ => rfl),
    _, _, _, _, _, _, _, _, _, isClassOf_mk _ _, isClassOf_mk _ _, isClassOf_mk _ _, hP⟩

/-! ### The framing number of a class -/

/-- Two framed tangles with one arc that are members of one class have the same framing number:
the number of full turns of the framing around the arc is an invariant of the class. -/
theorem framingNumber_eq_of_isClassOf {v w : List Bool} {f : FramedHom v w}
    {T T' : FramedTangleB 1 0} (h : f.IsClassOf T) (h' : f.IsClassOf T') :
    T'.framingNumber 0 = T.framingNumber 0 := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := freeEndIsotopic_of_isClassOf h h'
  obtain ⟨σ, hσ⟩ := FramedTangleB.exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1
    harc hF hFν h₀ h₀' h₁ h₁'
  have e := hσ 0
  rwa [Subsingleton.elim (σ 0) 0] at e

/-- The framing number of the strand whose framing makes `n` full turns is `n`, and that of the
straight strand with the blackboard framing is `0`. -/
theorem framingNumber_twist_and_strands (n : ℤ) :
    (FramedTangleB.twist n).framingNumber 0 = n ∧
      (FramedTangleB.strands [true]).framingNumber 0 = 0 := by
  refine ⟨FramedTangleB.framingNumber_of_turningFrame (FramedTangleB.twist n) 0 one_pos n
    (fun _ _ => rfl) (fun _ _ => rfl), ?_⟩
  have key := FramedTangleB.framingNumber_of_turningFrame (FramedTangleB.strands [true]) 0
    one_pos 0 (fun _ _ => rfl) (fun t _ => by
      simp only [TangleB.Curve.turningFrame, Int.cast_zero, mul_zero, zero_mul, Real.sin_zero,
        Real.cos_zero, neg_zero]
      rfl)
  simpa using key

/-- The strands whose framings make `n` and `m` full turns are members of one class only when
`n = m`; in particular the strand with one full right-handed twist and the strand with one full
left-handed twist have different classes. -/
theorem eq_of_isClassOf_twist {n m : ℤ} {v w : List Bool} {f : FramedHom v w}
    (h : f.IsClassOf (FramedTangleB.twist n)) (h' : f.IsClassOf (FramedTangleB.twist m)) :
    n = m := by
  have e := framingNumber_eq_of_isClassOf h h'
  rw [(framingNumber_twist_and_strands n).1, (framingNumber_twist_and_strands m).1] at e
  exact_mod_cast e.symm

/-- A strand whose framing makes a non-zero number of full turns and the straight strand with
the blackboard framing are never members of one class. -/
theorem not_isClassOf_twist_and_strands {n : ℤ} (hn : n ≠ 0) {v w : List Bool}
    (f : FramedHom v w) (h : f.IsClassOf (FramedTangleB.twist n)) :
    ¬ f.IsClassOf (FramedTangleB.strands [true]) := fun h' => by
  have e := framingNumber_eq_of_isClassOf h h'
  rw [(framingNumber_twist_and_strands n).1, (framingNumber_twist_and_strands n).2] at e
  exact hn (by exact_mod_cast e.symm)

/-! ### Composition and tensor product are well defined on classes -/

/-- Two classes of framed tangles, the second starting at the word at which the first ends,
have exactly one composite: whichever members of the two classes are stacked, the product has
the same class. -/
theorem existsUnique_isComp {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) :
    ∃! h : FramedHom u w, f.IsComp g h :=
  ⟨FramedHom.comp f g, FramedHom.isComp_comp f g,
    fun _ H => H.unique (FramedHom.isComp_comp f g)⟩

/-- Two classes of framed tangles have exactly one tensor product: whichever members of the two
classes are placed side by side, the result has the same class. -/
theorem existsUnique_isTensor {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z) :
    ∃! h : FramedHom (u ++ w) (v ++ z), f.IsTensor g h :=
  ⟨FramedHom.tensor f g, FramedHom.isTensor_tensor f g,
    fun _ H => H.unique (FramedHom.isTensor_tensor f g)⟩

/-- The class of a product of two framed tangles only depends on the classes of the factors:
products of framed tangles that are isotopic with free ends, factor by factor, have the same
class, even when the two products have different numbers of components a priori. -/
theorem mk_eq_mk_of_isProduct {u v w : List Bool} {a₁ c₁ a₂ c₂ a c a' c' : ℕ}
    {S S' : FramedTangleB a₁ c₁} {T T' : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    {U' : FramedTangleB a' c'} (hS : S.HasEnds u v) (hT : T.HasEnds v w)
    (iS : S.FreeEndIsotopic S') (iT : T.FreeEndIsotopic T') (hU : T.IsProduct S U)
    (hU' : T'.IsProduct S' U') (h : U.HasEnds u w) (h' : U'.HasEnds u w) :
    FramedHom.mk U h = FramedHom.mk U' h' := by
  have hS' := iS.hasEnds hS
  have hT' := iT.hasEnds hT
  rw [← FramedHom.comp_mk hS hT hU h, ← FramedHom.comp_mk hS' hT' hU' h',
    FramedHom.mk_eq_mk_of_freeEndIsotopic hS hS' iS,
    FramedHom.mk_eq_mk_of_freeEndIsotopic hT hT' iT]

/-- Composites of classes are associative: if `fg` is a composite of `f` and `g`, and `gh` one
of `g` and `h`, the composites of `fg` and `h` are the composites of `f` and `gh`. -/
theorem isComp_assoc {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom v w}
    {h : FramedHom w z} {fg : FramedHom u w} {gh : FramedHom v z} (k : FramedHom u z)
    (hfg : f.IsComp g fg) (hgh : g.IsComp h gh) : fg.IsComp h k ↔ f.IsComp gh k := by
  rw [(FramedHom.isComp_iff f g fg).1 hfg, (FramedHom.isComp_iff g h gh).1 hgh,
    FramedHom.isComp_iff, FramedHom.isComp_iff, FramedHom.comp_assoc]

/-- The class of the vertical strands is a unit for composites, on both sides and for every
class: no hypothesis on the members is needed. -/
theorem isComp_strands {u v : List Bool} (f : FramedHom u v) :
    (FramedHom.mk _ (strands_hasEnds u)).IsComp f f ∧
      f.IsComp (FramedHom.mk _ (strands_hasEnds v)) f :=
  ⟨(FramedHom.isComp_iff _ _ _).2 (FramedHom.strands_comp f).symm,
    (FramedHom.isComp_iff _ _ _).2 (FramedHom.comp_strands f).symm⟩

/-- The interchange law for composites and tensor products of classes: the tensor product of
the composites is the composite of the tensor products. -/
theorem isComp_isTensor_interchange {u v w x y z : List Bool} {f : FramedHom u v}
    {f' : FramedHom v w} {g : FramedHom x y} {g' : FramedHom y z} {ff : FramedHom u w}
    {gg : FramedHom x z} {fg : FramedHom (u ++ x) (v ++ y)} {fg' : FramedHom (v ++ y) (w ++ z)}
    (k : FramedHom (u ++ x) (w ++ z)) (hff : f.IsComp f' ff) (hgg : g.IsComp g' gg)
    (hfg : f.IsTensor g fg) (hfg' : f'.IsTensor g' fg') : ff.IsTensor gg k ↔ fg.IsComp fg' k := by
  rw [(FramedHom.isComp_iff f f' ff).1 hff, (FramedHom.isComp_iff g g' gg).1 hgg,
    (FramedHom.isTensor_iff f g fg).1 hfg, (FramedHom.isTensor_iff f' g' fg').1 hfg',
    FramedHom.isTensor_iff, FramedHom.isComp_iff, FramedHom.tensor_comp]

/-- The classes of framed tangles are the morphisms of a monoidal category on the sign words:
some category structure with a monoidal structure has a class map, so that its morphisms
correspond to the classes of framed tangles, its composition to stacking, its tensor product to
juxtaposition, and its identities, associators and unitors to vertical strands. -/
theorem exists_isClassMap :
    ∃ (_ : Category.{0} (List Bool)) (_ : MonoidalCategory (List Bool))
      (cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w), FramedHom.IsClassMap cls :=
  FramedHom.exists_isClassMap

/-! ### Consequences of being the category of framed tangles -/

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- In the category of framed tangles the morphisms from `v` to `w` correspond bijectively to
the classes of framed tangles from `v` to `w`. -/
theorem nonempty_hom_equiv_framedHom (h : IsFramedTangleCategory θ) (v w : List Bool) :
    Nonempty ((v ⟶ w) ≃ FramedHom v w) := by
  obtain ⟨cls, hcls, -⟩ := h
  exact ⟨Equiv.ofBijective _ (hcls.2.2.1 v w)⟩

/-- In the category of framed tangles the endomorphisms of the unit object correspond bijectively
to the classes of framed tangles without end points, the isotopy classes of framed links. -/
theorem end_unit_equiv_framedHom (h : IsFramedTangleCategory θ) :
    Nonempty ((𝟙_ (List Bool) ⟶ 𝟙_ (List Bool)) ≃ FramedHom [] []) := by
  obtain ⟨cls, hcls, -⟩ := h
  have key : ∀ X : List Bool, X = [] → Nonempty ((X ⟶ X) ≃ FramedHom [] []) := by
    rintro X rfl
    exact ⟨Equiv.ofBijective _ (hcls.2.2.1 [] [])⟩
  exact key _ hcls.2.1

/-- In the category of framed tangles the tensor product of two words is their concatenation,
the unit object is the empty word, and the right dual of a one-letter word is the word of the
opposite sign. -/
theorem objects_of_isFramedTangleCategory (h : IsFramedTangleCategory θ) :
    (∀ v w : List Bool, v ⊗ w = v ++ w) ∧ 𝟙_ (List Bool) = [] ∧
      ∀ s : Bool, ([s] : List Bool)ᘁ = [!s] := by
  obtain ⟨cls, hcls, -, -, hd⟩ := h
  exact ⟨hcls.1, hcls.2.1, fun s => (hd s).1⟩

/-- The monoidal category of framed tangles is strict: its associators and its unitors are the
identities, carried along equalities of words. -/
theorem associator_eq_eqToHom (h : IsFramedTangleCategory θ) :
    (∀ u v w : List Bool, ∃ p : (u ⊗ v) ⊗ w = u ⊗ v ⊗ w, (α_ u v w).hom = eqToHom p) ∧
      (∀ v : List Bool, ∃ p : 𝟙_ (List Bool) ⊗ v = v, (λ_ v).hom = eqToHom p) ∧
      ∀ v : List Bool, ∃ p : v ⊗ 𝟙_ (List Bool) = v, (ρ_ v).hom = eqToHom p := by
  obtain ⟨cls, hcls, -⟩ := h
  exact ⟨fun u v w => hcls.eq_eqToHom _ (hcls.isClassOf_associator u v w),
    fun v => hcls.eq_eqToHom _ (hcls.2.2.2.2.2.2.2.1 v),
    fun v => hcls.eq_eqToHom _ (hcls.isClassOf_rightUnitor v)⟩

/-- In the category of framed tangles the right dual of every word is isomorphic to the reversed
word with the opposite signs: the duals of the one-letter words determine all duals. -/
theorem nonempty_rightDual_iso (h : IsFramedTangleCategory θ) (v : List Bool) :
    Nonempty (vᘁ ≅ (v.reverse.map not)) := by
  obtain ⟨cls, hcls, -, -, hd⟩ := h
  have hunit : ∀ X : List Bool, X = 𝟙_ (List Bool) → Nonempty (Xᘁ ≅ X) := by
    rintro X rfl
    exact ⟨rightDualIso (@HasRightDual.exact _ _ _ _ (RightRigidCategory.rightDual _))
      exactPairingUnit⟩
  have hcons : ∀ X Y Z : List Bool, Z = X ⊗ Y → Nonempty (Zᘁ ≅ Yᘁ ⊗ Xᘁ) := by
    rintro X Y Z rfl
    exact ⟨rightDualIso (@HasRightDual.exact _ _ _ _ (RightRigidCategory.rightDual _))
      (ExactPairing.tensor : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ))⟩
  induction v with
  | nil => exact hunit [] hcls.2.1.symm
  | cons s v ih =>
    obtain ⟨e⟩ := hcons [s] v (s :: v) (hcls.1 [s] v).symm
    obtain ⟨i⟩ := ih
    refine ⟨e ≪≫ (whiskerRightIso i _) ≪≫ eqToIso ?_⟩
    rw [(hd s).1, hcls.1]
    simp

/-- In the category of framed tangles there is no morphism from the generating object to the
unit object: a tangle has an even number of end points. -/
theorem isEmpty_hom_singleton_nil (h : IsFramedTangleCategory θ) :
    IsEmpty (([true] : List Bool) ⟶ []) := by
  obtain ⟨cls, -, -⟩ := h
  exact ⟨fun f => (isEmpty_framedHom_singleton_nil true).false (cls f)⟩

/-- In the category of framed tangles the unit object has an endomorphism other than the
identity: the class of a framed circle. -/
theorem exists_end_unit_ne_id (h : IsFramedTangleCategory θ) :
    ∃ f : ([] : List Bool) ⟶ [], f ≠ 𝟙 [] := by
  obtain ⟨cls, hcls, -⟩ := h
  obtain ⟨x, -, hne⟩ := ring_ne_empty
  obtain ⟨f, rfl⟩ := (hcls.2.2.1 [] []).2 x
  exact ⟨f, fun hid => hne (hid ▸ hcls.2.2.2.1 [])⟩

/-- In the category of framed tangles a morphism from the empty word to a non-empty word
followed by a morphism back is never the identity of the empty word: the composite is the class
of a framed tangle with at least one component. -/
theorem comp_ne_id_nil (h : IsFramedTangleCategory θ) {v : List Bool} (hv : v ≠ [])
    (f : ([] : List Bool) ⟶ v) (g : v ⟶ []) : f ≫ g ≠ 𝟙 [] := by
  obtain ⟨cls, hcls, -⟩ := h
  intro hid
  have hc : (cls f).IsComp (cls g) (cls (f ≫ g)) := (hcls.2.2.2.2.1 f g _).2 rfl
  rw [hid] at hc
  exact not_isClassOf_strands_nil_of_isComp hv hc (hcls.2.2.2.1 [])

/-- In the category of framed tangles the inverse of the braiding of two upward strands is the
class of the opposite crossing, in which the strand from the bottom left passes behind: some
class map of the category sends the braiding of the word `[false]` with itself to the class of
the crossing `X₊` and its inverse to the class of the crossing `X₋`. -/
theorem exists_isClassMap_braiding_inv (h : IsFramedTangleCategory θ) :
    ∃ cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w, FramedHom.IsClassMap cls ∧
      (cls (β_ ([false] : List Bool) [false]).hom).IsClassOf
        (FramedTangleB.crossing true true true) ∧
      (cls (β_ ([false] : List Bool) [false]).inv).IsClassOf
        (FramedTangleB.crossing false true true) := by
  obtain ⟨cls, hcls, hβ, -⟩ := h
  refine ⟨cls, hcls, hβ false false, ?_⟩
  have key : ∀ (X : List Bool), X = [false, false] → ∀ b : X ≅ X,
      (cls b.hom).IsClassOf (FramedTangleB.crossing true true true) →
      (cls b.inv).IsClassOf (FramedTangleB.crossing false true true) := by
    rintro X rfl b hb
    obtain ⟨f, g, h0, hf, hg, hh, hc⟩ := isComp_crossing_crossing false
    obtain rfl : f = cls b.hom := eq_of_isClassOf hf hb
    obtain ⟨g', rfl⟩ := (hcls.2.2.1 _ _).2 g
    obtain rfl : h0 = cls (𝟙 _) := eq_of_isClassOf hh (hcls.2.2.2.1 _)
    have e : b.hom ≫ g' = 𝟙 _ := ((hcls.2.2.1 _ _).1 ((hcls.2.2.2.2.1 b.hom g' _).1 hc)).symm
    have e' : g' = b.inv := by
      rw [← Category.id_comp g', ← b.inv_hom_id, Category.assoc, e, Category.comp_id]
    rw [← e']
    exact hg
  exact key _ (hcls.1 [false] [false]) _ (hβ false false)

/-- In the category of framed tangles the braiding of two upward strands is not its own
inverse: the braiding is not a symmetry. -/
theorem braiding_hom_ne_inv (h : IsFramedTangleCategory θ) :
    (β_ ([false] : List Bool) [false]).hom ≠ (β_ ([false] : List Bool) [false]).inv := by
  obtain ⟨cls, -, hpos, hneg⟩ := exists_isClassMap_braiding_inv θ h
  intro e
  rw [e] at hpos
  exact not_isClassOf_crossing_pos_and_neg true true _ hpos hneg

/-- In the category of framed tangles the braiding of the generating object with itself is not
the identity morphism. -/
theorem braiding_ne_id (h : IsFramedTangleCategory θ) :
    (β_ ([true] : List Bool) [true]).hom ≠ 𝟙 (([true] : List Bool) ⊗ [true]) := by
  obtain ⟨cls, hcls, hβ, -⟩ := h
  intro hid
  have h1 := hβ true true
  rw [hid] at h1
  have h2 := hcls.2.2.2.1 (([true] : List Bool) ⊗ [true])
  rw [show (([true] : List Bool) ⊗ [true]) = [true, true] from hcls.1 [true] [true]] at h1 h2
  exact not_isClassOf_crossing_and_strands true false false true true _ h1 h2

end

/-! ### Uniqueness -/

/-- Two monoidal category structures on the type of sign words that are presented by class maps
are isomorphic by bijections between their morphism sets that respect the class maps, the
identities and the composition: the category is determined by its description through classes
of framed tangles. -/
theorem isClassMap_unique
    (C₁ : Category.{0} (List Bool)) (M₁ : @MonoidalCategory (List Bool) C₁)
    (C₂ : Category.{0} (List Bool)) (M₂ : @MonoidalCategory (List Bool) C₂)
    (cls₁ : ∀ {v w : List Bool}, (@Quiver.Hom (List Bool) C₁.toQuiver v w) → FramedHom v w)
    (cls₂ : ∀ {v w : List Bool}, (@Quiver.Hom (List Bool) C₂.toQuiver v w) → FramedHom v w)
    (h₁ : @FramedHom.IsClassMap C₁ M₁ @cls₁) (h₂ : @FramedHom.IsClassMap C₂ M₂ @cls₂) :
    ∃ e : ∀ v w : List Bool,
        (@Quiver.Hom (List Bool) C₁.toQuiver v w) ≃ (@Quiver.Hom (List Bool) C₂.toQuiver v w),
      (∀ (v w : List Bool) (f : @Quiver.Hom (List Bool) C₁.toQuiver v w),
        cls₂ (e v w f) = cls₁ f) ∧
      (∀ v : List Bool, e v v (@CategoryStruct.id _ C₁.toCategoryStruct v) =
        @CategoryStruct.id _ C₂.toCategoryStruct v) ∧
      ∀ (u v w : List Bool) (f : @Quiver.Hom (List Bool) C₁.toQuiver u v)
        (g : @Quiver.Hom (List Bool) C₁.toQuiver v w),
        e u w (@CategoryStruct.comp _ C₁.toCategoryStruct u v w f g) =
          @CategoryStruct.comp _ C₂.toCategoryStruct u v w (e u v f) (e v w g) := by
  obtain ⟨-, -, hb₁, hid₁, hc₁, -⟩ := h₁
  obtain ⟨-, -, hb₂, hid₂, hc₂, -⟩ := h₂
  have hspec : ∀ (v w : List Bool) (f : @Quiver.Hom (List Bool) C₁.toQuiver v w),
      cls₂ (((Equiv.ofBijective _ (hb₁ v w)).trans (Equiv.ofBijective _ (hb₂ v w)).symm) f) =
        cls₁ f := fun v w f =>
    (Equiv.ofBijective _ (hb₂ v w)).apply_symm_apply (cls₁ f)
  refine ⟨fun v w => (Equiv.ofBijective _ (hb₁ v w)).trans (Equiv.ofBijective _ (hb₂ v w)).symm,
    hspec, fun v => ?_, fun u v w f g => ?_⟩
  · apply (hb₂ v v).1
    rw [hspec]
    exact eq_of_isClassOf (hid₁ v) (hid₂ v)
  · apply (hb₂ u w).1
    rw [hspec]
    have h := (hc₁ f g _).2 rfl
    rw [← hspec u v f, ← hspec v w g] at h
    exact (hc₂ _ _ _).1 h

/-- Two braidings of one monoidal category structure on the sign words, in which the tensor
product of words is concatenation and the unit is the empty word, are equal as soon as they
have the same components on the pairs of one-letter words. Indeed the hexagon identities
express the braiding of a concatenation through the braidings of its factors, and the braiding
with the unit object is given by the unitors. -/
theorem braiding_eq_of_singleton [Category.{0} (List Bool)] [MonoidalCategory (List Bool)]
    (ht : ∀ v w : List Bool, v ⊗ w = v ++ w) (hu : 𝟙_ (List Bool) = [])
    (B₁ B₂ : BraidedCategory (List Bool))
    (h : ∀ s t : Bool, (@BraidedCategory.braiding _ _ _ B₁ [s] [t]).hom =
      (@BraidedCategory.braiding _ _ _ B₂ [s] [t]).hom) (v w : List Bool) :
    (@BraidedCategory.braiding _ _ _ B₁ v w).hom =
      (@BraidedCategory.braiding _ _ _ B₂ v w).hom := by
  let P : List Bool → List Bool → Prop := fun v w =>
    (@BraidedCategory.braiding _ _ _ B₁ v w).hom = (@BraidedCategory.braiding _ _ _ B₂ v w).hom
  have hPl : ∀ X Y w : List Bool, X = Y → P X w → P Y w := by
    rintro X _ w rfl hX
    exact hX
  have hPr : ∀ v X Y : List Bool, X = Y → P v X → P v Y := by
    rintro v X _ rfl hX
    exact hX
  have unitL : ∀ w : List Bool, P (𝟙_ (List Bool)) w := fun w =>
    (@braiding_tensorUnit_left _ _ _ B₁ w).trans (@braiding_tensorUnit_left _ _ _ B₂ w).symm
  have unitR : ∀ v : List Bool, P v (𝟙_ (List Bool)) := fun v =>
    (@braiding_tensorUnit_right _ _ _ B₁ v).trans (@braiding_tensorUnit_right _ _ _ B₂ v).symm
  have tensL : ∀ X Y Z : List Bool, P X Z → P Y Z → P (X ⊗ Y) Z := fun X Y Z hX hY => by
    change (@BraidedCategory.braiding _ _ _ B₁ X Z).hom = _ at hX
    change (@BraidedCategory.braiding _ _ _ B₁ Y Z).hom = _ at hY
    change (@BraidedCategory.braiding _ _ _ B₁ (X ⊗ Y) Z).hom = _
    rw [@BraidedCategory.braiding_tensor_left_hom _ _ _ B₁,
      @BraidedCategory.braiding_tensor_left_hom _ _ _ B₂, hX, hY]
  have tensR : ∀ X Y Z : List Bool, P X Y → P X Z → P X (Y ⊗ Z) := fun X Y Z hY hZ => by
    change (@BraidedCategory.braiding _ _ _ B₁ X Y).hom = _ at hY
    change (@BraidedCategory.braiding _ _ _ B₁ X Z).hom = _ at hZ
    change (@BraidedCategory.braiding _ _ _ B₁ X (Y ⊗ Z)).hom = _
    rw [@BraidedCategory.braiding_tensor_right_hom _ _ _ B₁,
      @BraidedCategory.braiding_tensor_right_hom _ _ _ B₂, hY, hZ]
  have single : ∀ (s : Bool) (w : List Bool), P [s] w := by
    intro s w
    induction w with
    | nil => exact hPr _ _ _ hu (unitR [s])
    | cons t w ih => exact hPr _ _ _ (ht [t] w) (tensR _ _ _ (h s t) ih)
  change P v w
  induction v with
  | nil => exact hPl _ _ _ hu (unitL w)
  | cons s v ih => exact hPl _ _ _ (ht [s] v) (tensL _ _ _ (single s w) ih)

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)]

/-- The braiding of the category of framed tangles is determined by the crossings: for a map
`cls` that presents a monoidal category structure on the sign words as the monoidal category
of framed tangles, two braidings whose components on the pairs of one-letter words both have
the crossings of `IsFramedTangleCategory` as their classes are equal on all pairs of words. So
that property, which prescribes the braiding on one-letter words only, fixes the braiding. -/
theorem braiding_unique {cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w}
    (hcls : FramedHom.IsClassMap cls) (B₁ B₂ : BraidedCategory (List Bool))
    (h₁ : ∀ s t : Bool, (cls (@BraidedCategory.braiding _ _ _ B₁ [s] [t]).hom).IsClassOf
      (FramedTangleB.crossing true (!s) (!t)))
    (h₂ : ∀ s t : Bool, (cls (@BraidedCategory.braiding _ _ _ B₂ [s] [t]).hom).IsClassOf
      (FramedTangleB.crossing true (!s) (!t))) (v w : List Bool) :
    (@BraidedCategory.braiding _ _ _ B₁ v w).hom =
      (@BraidedCategory.braiding _ _ _ B₂ v w).hom :=
  braiding_eq_of_singleton hcls.1 hcls.2.1 B₁ B₂
    (fun s t => (hcls.2.2.1 _ _).1 (eq_of_isClassOf (h₁ s t) (h₂ s t))) v w

end

/-! ### A non-example -/

/-- The category structure on the sign words with exactly one morphism between any two words. -/
@[reducible] def oneHomCategory : Category.{0} (List Bool) where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The monoidal structure on the category of sign words with one morphism between any two
words: the tensor product is concatenation and the unit is the empty word. -/
@[reducible] def oneHomMonoidal : @MonoidalCategory (List Bool) oneHomCategory :=
  letI := oneHomCategory
  { tensorObj := fun v w => v ++ w
    whiskerLeft := fun _ _ _ _ => ⟨⟩
    whiskerRight := fun _ _ => ⟨⟩
    tensorUnit := []
    associator := fun _ _ _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
    leftUnitor := fun _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
    rightUnitor := fun _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩ }

/-- The braiding of the category of sign words with one morphism between any two words. -/
@[reducible] def oneHomBraided : @BraidedCategory (List Bool) oneHomCategory oneHomMonoidal :=
  letI := oneHomCategory
  letI := oneHomMonoidal
  { braiding := fun _ _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩ }

/-- Right duals in the category of sign words with one morphism between any two words: the dual
of a one-letter word is the word of the opposite sign, as for framed tangles, and every other
word is its own dual. -/
@[reducible] def oneHomRigid : @RightRigidCategory (List Bool) oneHomCategory oneHomMonoidal :=
  letI := oneHomCategory
  letI := oneHomMonoidal
  { rightDual := fun v =>
      { rightDual := match v with
          | [s] => [!s]
          | w => w
        exact := { coevaluation' := ⟨⟩, evaluation' := ⟨⟩ } } }

/-- The identity automorphism of the identity functor of the category of sign words with one
morphism between any two words. -/
def oneHomTwist :
    @Iso (@Functor (List Bool) oneHomCategory (List Bool) oneHomCategory)
      (@Functor.category (List Bool) oneHomCategory (List Bool) oneHomCategory)
      (@Functor.id (List Bool) oneHomCategory) (@Functor.id (List Bool) oneHomCategory) :=
  @Iso.refl _ (@Functor.category (List Bool) oneHomCategory (List Bool) oneHomCategory) _

/-- The structure with one morphism between any two words has the objects, the tensor product,
the unit and the duals of one-letter words that the category of framed tangles has. -/
theorem oneHom_objects :
    (∀ v w : List Bool, @MonoidalCategoryStruct.tensorObj (List Bool) oneHomCategory
        oneHomMonoidal.toMonoidalCategoryStruct v w = v ++ w) ∧
      @MonoidalCategoryStruct.tensorUnit (List Bool) oneHomCategory
        oneHomMonoidal.toMonoidalCategoryStruct = [] ∧
      ∀ s : Bool, @HasRightDual.rightDual (List Bool) oneHomCategory oneHomMonoidal [s]
        (@RightRigidCategory.rightDual (List Bool) oneHomCategory oneHomMonoidal oneHomRigid [s]) =
          [!s] :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- The category of sign words with exactly one morphism between any two words, with
concatenation as tensor product, its braiding, its duals and the identity as twist, is not the
category of framed tangles, although its objects, tensor product, unit and duals of letters are
the right ones: it has a morphism from the generating object to the unit object, and no framed
tangle has one end point. -/
theorem not_isFramedTangleCategory_oneHom :
    ¬ @TangleB.IsFramedTangleCategory oneHomCategory oneHomMonoidal oneHomBraided oneHomRigid
      oneHomTwist := fun h =>
  (@isEmpty_hom_singleton_nil oneHomCategory oneHomMonoidal oneHomBraided oneHomRigid _ h).false
    PUnit.unit

/-! ### The twist is determined by its component at the generating object -/

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- In the category of framed tangles the twist of the unit object is the identity morphism. -/
theorem twist_app_unit (h : IsFramedTangleCategory θ) :
    θ.hom.app (𝟙_ (List Bool)) = 𝟙 (𝟙_ (List Bool)) := by
  obtain ⟨cls, -, -, ⟨hφ, -⟩, -⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ (List Bool) ⟶ 𝟙_ (List Bool), t = θ.hom.app (𝟙_ (List Bool)) :=
    ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t : 𝟙_ (List Bool) ⟶ 𝟙_ (List Bool), t = θ.inv.app (𝟙_ (List Bool)) :=
    ⟨_, rfl⟩
  have hβ : (β_ (𝟙_ (List Bool)) (𝟙_ (List Bool))).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have e1 : θ.hom.app (𝟙_ (List Bool) ⊗ 𝟙_ (List Bool)) = t ⊗ₘ t := by
    rw [hφ, hβ, Category.id_comp, Category.id_comp, ht]
  have e2 : (λ_ (𝟙_ (List Bool))).hom ≫ t =
      θ.hom.app (𝟙_ (List Bool) ⊗ 𝟙_ (List Bool)) ≫ (λ_ (𝟙_ (List Bool))).hom := by
    rw [ht]
    exact θ.hom.naturality (λ_ (𝟙_ (List Bool))).hom
  have e3 : (t ⊗ₘ t) ≫ (λ_ (𝟙_ (List Bool))).hom = (λ_ (𝟙_ (List Bool))).hom ≫ t ≫ t := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      ← rightUnitor_naturality_assoc]
  rw [e1, e3] at e2
  have e4 : t = t ≫ t := (cancel_epi (λ_ (𝟙_ (List Bool))).hom).1 e2
  have e5 : t ≫ t' = 𝟙 _ := by
    rw [ht, ht']
    exact θ.hom_inv_id_app _
  rw [← ht]
  calc t = (t ≫ t) ≫ t' := by rw [Category.assoc, e5, Category.comp_id]
    _ = 𝟙 _ := by rw [← e4, e5]

/-- In the category of framed tangles the twist is determined by its component at the
generating object: if `θ` is the twist of the category of framed tangles and `θ'` is the twist
of the same structure on the sign words with the same component at the word `[true]`, then
`θ = θ'`. Indeed the quotient of two twists is multiplicative, so it is the identity at the
word `[false]`, the dual of `[true]`, and then at every word. -/
theorem twist_unique (h : IsFramedTangleCategory θ) {θ' : 𝟭 (List Bool) ≅ 𝟭 (List Bool)}
    (h' : IsFramedTangleCategory θ') (h1 : θ.hom.app [true] = θ'.hom.app [true]) : θ = θ' := by
  obtain ⟨ht, hu, hd⟩ := objects_of_isFramedTangleCategory θ h
  have hunit := twist_app_unit θ h
  have hunit' := twist_app_unit θ' h'
  obtain ⟨-, -, -, ⟨hφ, -⟩, -⟩ := h
  obtain ⟨-, -, -, ⟨hφ', -⟩, -⟩ := h'
  -- a morphism of a dual object that is absorbed by the coevaluation is the identity
  have zig : ∀ (X : List Bool) (f : (Xᘁ : List Bool) ⟶ Xᘁ),
      η_ X (Xᘁ : List Bool) ≫ X ◁ f = η_ X (Xᘁ : List Bool) → f = 𝟙 _ := by
    intro X f hf
    have e := ExactPairing.coevaluation_evaluation (X := X) (Y := (Xᘁ : List Bool))
    have e2 : (Xᘁ : List Bool) ◁ (η_ X (Xᘁ : List Bool) ≫ X ◁ f) ≫
        (α_ (Xᘁ : List Bool) X (Xᘁ : List Bool)).inv ≫ ε_ X (Xᘁ : List Bool) ▷ (Xᘁ : List Bool) =
        (ρ_ (Xᘁ : List Bool)).hom ≫ f ≫ (λ_ (Xᘁ : List Bool)).inv := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange, ← Category.assoc,
        ← Category.assoc, Category.assoc ((Xᘁ : List Bool) ◁ η_ X (Xᘁ : List Bool)), e,
        Category.assoc, ← leftUnitor_inv_naturality]
    rw [hf, e] at e2
    have e3 := (cancel_epi (ρ_ (Xᘁ : List Bool)).hom).1 e2
    exact ((cancel_mono (λ_ (Xᘁ : List Bool)).inv).1 (by rw [Category.id_comp]; exact e3)).symm
  -- the two twists agree at the dual of the generating object
  have hdual : θ.hom.app (([true] : List Bool)ᘁ) = θ'.hom.app (([true] : List Bool)ᘁ) := by
    obtain ⟨a, ha⟩ : ∃ a : (([true] : List Bool)ᘁ : List Bool) ⟶ ([true] : List Bool)ᘁ,
        a = θ.hom.app (([true] : List Bool)ᘁ) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : (([true] : List Bool)ᘁ : List Bool) ⟶ ([true] : List Bool)ᘁ,
        b = θ.inv.app (([true] : List Bool)ᘁ) := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a : (([true] : List Bool)ᘁ : List Bool) ⟶ ([true] : List Bool)ᘁ,
        a = θ'.hom.app (([true] : List Bool)ᘁ) := ⟨_, rfl⟩
    obtain ⟨t, ht1⟩ : ∃ t : ([true] : List Bool) ⟶ [true], t = θ.hom.app [true] := ⟨_, rfl⟩
    have hab : a ≫ b = 𝟙 _ := by
      rw [ha, hb]
      exact θ.hom_inv_id_app _
    have n1 : η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫
        (β_ ([true] : List Bool) ([true] : List Bool)ᘁ).hom ≫
        (β_ (([true] : List Bool)ᘁ) ([true] : List Bool)).hom ≫ t ▷ _ ≫ _ ◁ a =
        η_ ([true] : List Bool) ([true] : List Bool)ᘁ := by
      have n := θ.hom.naturality (η_ ([true] : List Bool) ([true] : List Bool)ᘁ)
      rw [hunit, hφ] at n
      rw [ht1, ha, ← MonoidalCategory.tensorHom_def]
      simpa using n
    have n2 : η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫
        (β_ ([true] : List Bool) ([true] : List Bool)ᘁ).hom ≫
        (β_ (([true] : List Bool)ᘁ) ([true] : List Bool)).hom ≫ t ▷ _ ≫ _ ◁ a' =
        η_ ([true] : List Bool) ([true] : List Bool)ᘁ := by
      have n := θ'.hom.naturality (η_ ([true] : List Bool) ([true] : List Bool)ᘁ)
      rw [hunit', hφ'] at n
      rw [ht1, h1, ha', ← MonoidalCategory.tensorHom_def]
      simpa using n
    have n3 : η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫ [true] ◁ (b ≫ a') =
        η_ ([true] : List Bool) ([true] : List Bool)ᘁ := by
      have n4 : η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫ [true] ◁ b =
          η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫
          (β_ ([true] : List Bool) ([true] : List Bool)ᘁ).hom ≫
          (β_ (([true] : List Bool)ᘁ) ([true] : List Bool)).hom ≫ t ▷ _ := by
        conv_lhs => rw [← n1]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp, hab, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, n4]
      simpa only [Category.assoc] using n2
    have n5 := zig [true] (b ≫ a') n3
    rw [← ha, ← ha']
    calc a = a ≫ (b ≫ a') := by rw [n5, Category.comp_id]
      _ = a' := by rw [← Category.assoc, hab, Category.id_comp]
  have key : ∀ w : List Bool, θ.hom.app w = θ'.hom.app w := by
    intro w
    induction w with
    | nil =>
      have : ∀ X : List Bool, X = 𝟙_ (List Bool) → θ.hom.app X = θ'.hom.app X := by
        rintro X rfl
        rw [hunit, hunit']
      exact this [] hu.symm
    | cons s w ih =>
      have hs : θ.hom.app [s] = θ'.hom.app [s] := by
        cases s with
        | true => exact h1
        | false =>
          have : ∀ X : List Bool, X = ([true] : List Bool)ᘁ → θ.hom.app X = θ'.hom.app X := by
            rintro X rfl
            exact hdual
          exact this [false] (hd true).symm
      have : ∀ X : List Bool, X = ([s] : List Bool) ⊗ w → θ.hom.app X = θ'.hom.app X := by
        rintro X rfl
        rw [hφ [s] w, hφ' [s] w, hs, ih]
      exact this (s :: w) (ht [s] w).symm
  ext w
  exact key w

end

/-! ### The twist is not trivial -/

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- In the category of framed tangles the twist of the generating object is not the identity
morphism: a full turn of a ribbon cannot be undone by an isotopy. -/
theorem twist_app_ne_id (h : IsFramedTangleCategory θ) :
    θ.hom.app ([true] : List Bool) ≠ 𝟙 ([true] : List Bool) := by
  obtain ⟨cls, hcls, -, ⟨-, hθ⟩, -⟩ := h
  intro hid
  rw [hid] at hθ
  exact not_isClassOf_twist_and_strands one_ne_zero _ hθ (hcls.2.2.2.1 [true])

/-- In the category of framed tangles the twist of the generating object is a class of strands
whose framing makes exactly one full right-handed turn: for some class map of the category,
every member with one arc of the class of `θ_[true]` has framing number `1`. The braiding of two
parallel strands being the positive crossing, twist and braiding have the same handedness, as
the balancing axiom requires. -/
theorem framingNumber_twist_app (h : IsFramedTangleCategory θ) :
    ∃ cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w, FramedHom.IsClassMap cls ∧
      ∀ T : FramedTangleB 1 0, (cls (θ.hom.app [true])).IsClassOf T → T.framingNumber 0 = 1 := by
  obtain ⟨cls, hcls, -, ⟨-, hθ⟩, -⟩ := h
  refine ⟨cls, hcls, fun T hT => ?_⟩
  have e := framingNumber_eq_of_isClassOf hθ hT
  rw [show FramedTangleB.fullTwist = FramedTangleB.twist 1 from rfl,
    (framingNumber_twist_and_strands 1).1] at e
  exact_mod_cast e

end

/-! ### The twist through the braiding and the duality, and its square -/

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- In the category of framed tangles the twist of the generating object `V = [true]` is
expressed through the braiding and the duality, `θ_V = (1_V ⊗ ev) ∘ (c_{V,V} ⊗ 1_{V*}) ∘
(1_V ⊗ coev)` with `coev` the coevaluation of `V` and `ev` the evaluation of `V* = [false]`:
it is `a ≫ b ≫ c` for morphisms `a`, `b`, `c` whose classes are tensor products of the classes
of these morphisms. So the twist and the braiding have the same handedness. -/
theorem twist_app_eq_curl (h : IsFramedTangleCategory θ) :
    ∃ (cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w)
      (a : ([true] : List Bool) ⟶ [true, true, false])
      (b : ([true, true, false] : List Bool) ⟶ [true, true, false])
      (c : ([true, true, false] : List Bool) ⟶ [true]), FramedHom.IsClassMap cls ∧
      (cls (𝟙 [true])).IsTensor (cls (η_ ([true] : List Bool) ([true] : List Bool)ᘁ)) (cls a) ∧
      (cls (β_ ([true] : List Bool) [true]).hom).IsTensor (cls (𝟙 [false])) (cls b) ∧
      (cls (𝟙 [true])).IsTensor (cls (ε_ ([false] : List Bool) ([false] : List Bool)ᘁ)) (cls c) ∧
      θ.hom.app [true] = a ≫ b ≫ c := by
  obtain ⟨cls, hcls, hβ, ⟨-, hθ⟩, hd⟩ := h
  obtain ⟨f, g, k, m, t, hf, hg, hk, hfg, hmk, ht⟩ := isComp_curl_twist (hcls.2.2.2.1 [true])
    (hcls.2.2.2.1 [false]) (hd true).2.1 (hd false).2.2 (hβ true true)
  obtain ⟨a, rfl⟩ := (hcls.2.2.1 _ _).2 f
  obtain ⟨b, rfl⟩ := (hcls.2.2.1 _ _).2 g
  obtain ⟨c, rfl⟩ := (hcls.2.2.1 _ _).2 k
  obtain rfl := (hcls.2.2.2.2.1 a b m).1 hfg
  have e := (eq_of_isClassOf hθ ht).trans ((hcls.2.2.2.2.1 (a ≫ b) c t).1 hmk)
  exact ⟨cls, a, b, c, hcls, hf, hg, hk, ((hcls.2.2.1 _ _).1 e).trans (Category.assoc a b c)⟩

/-- In the category of framed tangles the square of the twist of the generating object is the
class of the strand with two full turns. -/
theorem twist_app_comp_twist_app (h : IsFramedTangleCategory θ) :
    ∃ cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w, FramedHom.IsClassMap cls ∧
      (cls (θ.hom.app [true] ≫ θ.hom.app [true])).IsClassOf (FramedTangleB.twist 2) := by
  obtain ⟨cls, hcls, -, ⟨-, hθ⟩, -⟩ := h
  obtain ⟨f, g, k, hf, hg, hk, hc⟩ := isComp_twist_twist 1 1
  obtain rfl := eq_of_isClassOf hf hθ
  obtain rfl := eq_of_isClassOf hg hθ
  obtain rfl := (hcls.2.2.2.2.1 _ _ k).1 hc
  exact ⟨cls, hcls, hk⟩

end

/-! ### The twist is unique and compatible with the duals -/

/-- A morphism whose class is a tensor product of the classes of `f` and `g` is the morphism
`f ⊗ₘ g`, the tensor product of two words being their concatenation. -/
theorem eq_tensorHom_of_isTensor [Category.{0} (List Bool)] [MonoidalCategory (List Bool)]
    {cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w}
    (hcls : FramedHom.IsClassMap cls) {u v w z X Y : List Bool} (f : u ⟶ v) (g : w ⟶ z)
    (hX : X = u ⊗ w) (hY : Y = v ⊗ z) (a : X ⟶ Y)
    (h : (cls f).IsTensor (cls g) (cls a)) :
    a = eqToHom hX ≫ (f ⊗ₘ g) ≫ eqToHom hY.symm := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hcls.2.2.1 _ _).1 ((hcls.2.2.2.2.2.1 f g _).1 h)

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- The twist of the category of framed tangles is unique: two automorphisms of the identity
functor that are twists of the category of framed tangles for the same structure on the sign
words are equal. Indeed the component at the generating object is determined by the braiding
and the duality, and it determines the twist. -/
theorem twist_eq_of_isFramedTangleCategory (h : IsFramedTangleCategory θ)
    {θ' : 𝟭 (List Bool) ≅ 𝟭 (List Bool)} (h' : IsFramedTangleCategory θ') : θ = θ' := by
  refine twist_unique θ h h' ?_
  obtain ⟨ht, hu, hd⟩ := objects_of_isFramedTangleCategory θ h
  obtain ⟨cls, a, b, c, hcls, ha, hb, hc, e⟩ := twist_app_eq_curl θ h
  obtain ⟨cls', a', b', c', hcls', ha', hb', hc', e'⟩ := twist_app_eq_curl θ' h'
  have hX1 : ([true] : List Bool) = [true] ⊗ 𝟙_ (List Bool) := by
    rw [ht, hu]
    rfl
  have hY1 : ([true, true, false] : List Bool) =
      [true] ⊗ (([true] : List Bool) ⊗ ([true] : List Bool)ᘁ) := by
    rw [hd true, ht, ht]
    rfl
  have hX2 : ([true, true, false] : List Bool) = (([true] : List Bool) ⊗ [true]) ⊗ [false] := by
    rw [ht, ht]
    rfl
  have hX3 : ([true, true, false] : List Bool) =
      [true] ⊗ ((([false] : List Bool)ᘁ) ⊗ ([false] : List Bool)) := by
    rw [hd false, ht, ht]
    rfl
  rw [e, e', eq_tensorHom_of_isTensor hcls _ _ hX1 hY1 a ha,
    eq_tensorHom_of_isTensor hcls' _ _ hX1 hY1 a' ha',
    eq_tensorHom_of_isTensor hcls _ _ hX2 hX2 b hb,
    eq_tensorHom_of_isTensor hcls' _ _ hX2 hX2 b' hb',
    eq_tensorHom_of_isTensor hcls _ _ hX3 hX1 c hc,
    eq_tensorHom_of_isTensor hcls' _ _ hX3 hX1 c' hc']

/-- The category of framed tangles is a ribbon category, whatever structure presents it: every
twist `θ` of a structure that is the category of framed tangles is compatible with the duals,
`(θ_X)* = θ_{X*}` for every word `X`. The balancing axiom alone does not give this. It holds
for the one-letter words because the full turn of the framing is the curl of the strand and its
inverse is the curl with the opposite crossing (the first Reidemeister move for framed
tangles), and then for all words, the condition being closed under tensor products and not
depending on the chosen dual. -/
theorem isRibbon_of_isFramedTangleCategory (h : IsFramedTangleCategory θ) :
    TensorCat.IsRibbon θ := by
  obtain ⟨cls, hcls, hβ, ⟨hθ, hθ1⟩, hd⟩ := h
  refine ⟨hθ, ?_⟩
  have hdt : (([true] : List Bool)ᘁ : List Bool) = [false] := (hd true).1
  have hdf : (([false] : List Bool)ᘁ : List Bool) = [true] := (hd false).1
  -- the word `[true]` is a dual of its dual, by the pairing of `[false]`
  obtain ⟨Q, -, hQε⟩ := FramedHom.IsClassMap.exists_exactPairing_of_eq (cls := cls)
    (X := [false]) (Y := (([false] : List Bool)ᘁ : List Bool))
    (X' := (([true] : List Bool)ᘁ : List Bool)) (Y' := [true]) hdt.symm hdf
  -- the twist of `[true]` is the curl, and its inverse the curl with the opposite crossing
  have aux : ∀ D : List Bool, D = [false] → ∀ (P : ExactPairing ([true] : List Bool) D)
      (Q : ExactPairing D ([true] : List Bool)),
      (cls (@ExactPairing.coevaluation _ _ _ [true] D P)).IsClassOf (FramedTangleB.cup true) →
      (cls (@ExactPairing.evaluation _ _ _ D [true] Q)).IsClassOf (FramedTangleB.cap false) →
      Pivotal.rightPartialTrace ([true] : List Bool) D (β_ [true] [true]).hom =
          θ.hom.app [true] ∧
        Pivotal.rightPartialTrace ([true] : List Bool) D (β_ [true] [true]).hom ≫
          Pivotal.rightPartialTrace ([true] : List Bool) D (β_ [true] [true]).inv =
            𝟙 [true] := by
    rintro D rfl P Q hη hε
    exact hcls.rightPartialTrace_braiding (hβ true true) hη hε hθ1
  obtain ⟨h₁, h₂'⟩ := aux _ hdt inferInstance Q (hd true).2.1 (hQε _ (hd false).2.2)
  have h₂ : @Pivotal.rightPartialTrace _ _ _ ([true] : List Bool) (([true] : List Bool)ᘁ)
      _ Q _ _ (β_ [true] [true]).inv = θ.inv.app [true] := by
    rw [h₁] at h₂'
    have e := congrArg (fun f => θ.inv.app ([true] : List Bool) ≫ f) h₂'
    simpa using e
  -- the mates of the twists of the two one-letter words
  let P : List Bool → Prop := fun X =>
    Pivotal.rightMate X (Xᘁ : List Bool) X (Xᘁ : List Bool) (θ.hom.app X) =
      θ.hom.app (Xᘁ : List Bool)
  have hP : ∀ X Y : List Bool, X = Y → P X → P Y := by
    rintro X _ rfl hX
    exact hX
  have Pt : P [true] := @TensorCat.IsTwist.rightMate_app_of_curl _ _ _ _ θ hθ [true]
    (([true] : List Bool)ᘁ) _ Q h₁ h₂
  have Pf : P [false] := by
    have e := @TensorCat.IsTwist.rightMate_app_dual_of_curl _ _ _ _ θ hθ [true]
      (([true] : List Bool)ᘁ) _ Q h₁ h₂
    exact hP _ _ hdt (@TensorCat.rightMate_twist_of_rightMate_twist _ _ _ θ
      (([true] : List Bool)ᘁ) [true] ((([true] : List Bool)ᘁ : List Bool)ᘁ) Q _ e)
  intro X
  change P X
  induction X with
  | nil => exact hP _ _ hcls.tensorUnit_eq (hθ.rightMate_app_unit _)
  | cons s w ih =>
    have hs : P [s] := by
      cases s
      · exact Pf
      · exact Pt
    exact hP _ _ (hcls.tensorObj_eq [s] w) (hθ.rightMate_app_tensor_rightDual hs ih)

end

/-! ### Closed tangles -/

section

variable [Category.{0} (List Bool)] [MonoidalCategory (List Bool)] [BraidedCategory (List Bool)]
  [RightRigidCategory (List Bool)] (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool))

/-- In the category of framed tangles the coevaluation of the generating object followed by the
braiding and the evaluation, a closed ribbon with one kink, is not the identity of the unit
object. -/
theorem coevaluation_braiding_evaluation_ne_id (h : IsFramedTangleCategory θ) :
    η_ ([true] : List Bool) ([true] : List Bool)ᘁ ≫
      (β_ ([true] : List Bool) ([true] : List Bool)ᘁ).hom ≫
        ε_ ([true] : List Bool) ([true] : List Bool)ᘁ ≠ 𝟙 (𝟙_ (List Bool)) := by
  obtain ⟨ht, hu, hd⟩ := objects_of_isFramedTangleCategory θ h
  have hv : (([true] : List Bool) ⊗ (([true] : List Bool)ᘁ)) ≠ [] := by
    rw [ht, hd true]
    simp
  have key : ∀ u : List Bool, u = [] → ∀ (f : u ⟶ ([true] : List Bool) ⊗ (([true] : List Bool)ᘁ))
      (g : ([true] : List Bool) ⊗ (([true] : List Bool)ᘁ) ⟶ u), f ≫ g ≠ 𝟙 u := by
    rintro u rfl f g
    exact comp_ne_id_nil θ h hv f g
  exact key _ hu _ _

end

/-- The category of framed tangles exists: some category structure on the sign words, with a
monoidal structure, a braiding, right duals and an automorphism of the identity functor, is the
category of framed tangles with its twist, so the tests on such structures are not vacuous.
The structure is the category presented by crossings, cups and caps with the relations of a
ribbon category; its morphisms correspond to the classes of framed tangles, since every class
is the class of a word in the generators and words with one class give one morphism. -/
theorem exists_isFramedTangleCategory :
    ∃ (_ : Category.{0} (List Bool)) (_ : MonoidalCategory (List Bool))
      (_ : BraidedCategory (List Bool)) (_ : RightRigidCategory (List Bool))
      (θ : 𝟭 (List Bool) ≅ 𝟭 (List Bool)), IsFramedTangleCategory θ :=
  ⟨(inferInstance : Category RibbonCat), (inferInstance : MonoidalCategory RibbonCat),
    (inferInstance : BraidedCategory RibbonCat), (inferInstance : RightRigidCategory RibbonCat),
    RibbonCat.twist,
    (FramedHom.stacking.realisation (FramedHom.stacking.bijective_real
      FramedHom.stacking.exists_wordClass_eq
      FramedHom.stacking.ofWord_eq_of_wordClass_eq)).isFramedTangleCategory⟩

end TangleB.CategorySanity
