/-
Tests for the Kirby tangles drawn by a diagram.
-/
import Canon.Lemmas.StatementNotions.DrawnEnds
import Canon.Lemmas.StatementNotions.KirbyDrawing.Planar
import Canon.Lemmas.StatementNotions.KirbyDrawing.RisingStrands
import Canon.Lemmas.StatementNotions.RelativeCobordism.Directions
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnCrossings
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDisks
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnLabels
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnUndotted
import Canon.Lemmas.Tangle.Ribbon.LeftCurl
import Canon.StatementNotions.DrawnTangle
import Canon.Tangle.FramedRibbon.Sanity

/-!
# Tests for the Kirby tangles drawn by a diagram

The projection of a drawn Kirby tangle maps the disks of the dotted unknots bijectively onto
disjoint planar disks, and has the crossings of the diagram.  On its way up a strand passes behind a
dotted unknot and then in front of it.  So vertical strands are drawn with a disk that rises to the
back, and neither with a horizontal disk nor with one that rises to the front; and isotopic Kirby
tangles may have different diagrams.  A Kirby tangle has the ends and the dotted unknots of its
diagram, and the strands through a dotted unknot pierce its disk.  The undotted arcs join the ends
which the diagram joins.  Every diagram draws a Kirby tangle, and every Kirby tangle without dotted
unknots is isotopic to one that is drawn.  A diagram draws one framed tangle up to the directions of
the components, and two diagrams without dotted unknots which draw the same Kirby tangle are related
by a 2-deformation.  The numbers and the parameters of the components do not matter.
-/

noncomputable section

open CategoryTheory MonoidalCategory Kirby Metric Set TangleB
open FurtherTheory.KirbyArcs (arcLabels)
open scoped ContDiff

namespace StatementNotions.DrawnTangleSanity

variable {a c m p q : ℕ} {D : KirbyDiagram p q} {K K' : KirbyTangle a c m}

/-! ### The projection -/

/-- **The disks of the dotted unknots project bijectively onto disjoint planar disks.** -/
theorem eq_of_proj_disk_eq (h : Draws D K) {i j : Fin m} {w w' : ℂ} (hw : w ∈ closedBall 0 1)
    (hw' : w' ∈ closedBall 0 1) (e : proj (K.disk i w) = proj (K.disk j w')) : i = j ∧ w = w' :=
  (KirbyDrawing.hasRegularProjection_of_draws h).2 i j w hw w' hw' e

/-- **The planar diagram of a Kirby tangle has the crossings of the expression that draws it.** -/
theorem encard_crossings (h : Draws D K) : K.eraseDots.crossings.encard = numCrossings D :=
  h.encard_crossings

/-! ### Ends and dotted unknots -/

/-- **The ends of a Kirby tangle are those of its diagram.** -/
theorem card_source_card_target (h : Draws D K) : K.source.card = p ∧ K.target.card = q :=
  ⟨h.card_source, h.card_target⟩

/-- **A Kirby tangle has the dotted unknots of its diagram.** -/
theorem numDots_eq (h : Draws D K) : numDots D = m :=
  h.numDots_eq

/-- **The strands through a dotted unknot pierce its disk once each.** -/
theorem ncard_pierced {n : ℕ} (h : Draws (KirbyDiagram.ring n) K) (i : Fin m) :
    (K.carrier ∩ K.disk i '' closedBall 0 1).ncard = n :=
  h.ncard_pierced i

theorem numDots_strands (h : p = q) : numDots (KirbyDiagram.strands h) = 0 := by
  subst h
  rfl

/-- **Dotted and undotted circles are told apart**, round the same strands too. -/
theorem not_draws_meridianCircle {n : ℕ} (h : Draws (KirbyDiagram.ring n) K) :
    ¬ Draws (KirbyDiagram.meridianCircle n) K := fun h' => by
  have e := h.numDots_eq.trans h'.numDots_eq.symm
  simp [KirbyDiagram.meridianCircle, numDots, numDots_strands] at e

/-- **A strand passes behind a dotted unknot on its way up, and then in front of it.** -/
theorem exists_inFront {n : ℕ} (h : Draws (KirbyDiagram.ring n) K) (i : Fin a) (j : Fin m) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∃ w ∈ sphere (0 : ℂ) 1, ∃ w' ∈ sphere (0 : ℂ) 1,
      InFront (K.disk j w) (K.arc i t) ∧ InFront (K.arc i t') (K.disk j w') ∧
        0 < ((K.arc i 1).2.2 - (K.arc i 0).2.2) * (t' - t) :=
  h.risesToFront i j

/-- **Vertical strands with a dotted unknot around them are drawn if and only if the disk of the
unknot rises to the back**: it may neither be horizontal nor rise to the front.  Its direction is
free. -/
theorem draws_ring_iff {v : List Bool} (hv : v ≠ []) {K : KirbyTangle v.length 0 1} {b k : ℝ}
    (hb : |b| ≤ 1 / 2) (hk : |k| ≤ 1 / 4) (hK : K.toFramedTangleB = FramedTangleB.strands v)
    (hd : ∀ i w, K.disk i w =
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, b * w.im,
        1 / 2 + k * w.im)) : Draws (KirbyDiagram.ring v.length) K ↔ 0 < b * k := by
  constructor
  · intro h
    have ha (i : Fin v.length) (t : ℝ) :
        K.arc i t = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if v.get i then 1 - t else t) := by
      rw [hK]
      exact strands_arc v i t
    obtain ⟨t, -, t', -, w, -, w', -, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ :=
      exists_inFront h ⟨0, List.length_pos_iff.2 hv⟩ 0
    replace h₁ := congrArg Prod.snd h₁
    replace h₃ := congrArg Prod.snd h₃
    simp only [proj, hd, ha] at h₁ h₂ h₃ h₄ h₅
    have h₆ : 0 < b * (w'.im - w.im) := by linarith
    have h₇ : 0 < k * (w'.im - w.im) := by split_ifs at h₁ h₃ h₅ <;> linarith
    refine pos_of_mul_pos_left (b := (w'.im - w.im) ^ 2) ?_ (sq_nonneg _)
    linarith [mul_pos h₆ h₇]
  intro h₀
  -- the disk is turned into that of the elementary diagram with the same direction
  obtain ⟨s, e, he, hs, hb₀, hk₀⟩ : ∃ (s : Bool) (e : ℝ), e * e = 1 ∧
      (∀ y : ℝ, cond s y (-y) = e * y) ∧ 0 < e * b ∧ 0 < e * k := by
    rcases mul_pos_iff.1 h₀ with h | h
    · exact ⟨true, 1, by simp, by simp, by simpa using h⟩
    · exact ⟨false, -1, by simp, by simp, by simpa using h⟩
  have he₁ : |e| = 1 := by
    rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, sq, he, one_pow]
  let g (y x s : ℝ) : ℝ := e * (y + s.smoothTransition * (e * x - y))
  have hg {x y : ℝ} (hx : 0 < e * x) (hxy : |x| ≤ y) (s : ℝ) : g y x s ≠ 0 ∧ |g y x s| ≤ y := by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 : e * x ≤ y := (le_abs_self _).trans (by rwa [abs_mul, he₁, one_mul])
    have h4 : 0 < y + s.smoothTransition * (e * x - y) := by nlinarith
    rw [← abs_pos, abs_mul, he₁, one_mul, abs_of_pos h4]
    exact ⟨h4, by nlinarith⟩
  let T (s : ℝ) : KirbyTangle v.length 0 1 := .ofDisks (FramedTangleB.strands v) _
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    (areSpanningDisks_slope v (hg hb₀ hb s).1 (hg hb₀ hb s).2 (hg hk₀ hk s).2)
  refine (Draws.ring v s).planarIsotopy ⟨_, T, KirbyDrawing.isRescaling_refl _,
    FramedTangleB.isSmoothFamily_const _, fun _ => ?_, fun s =>
      KirbyTangle.hasRegularProjection_of_disk (hg hk₀ hk s).1 rfl fun _ => rfl, .refl _, ?_,
        hK ▸ .refl _, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1.smoothTransition :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    simp only [T, KirbyTangle.ofDisks, g]
    fun_prop
  · congr 1
    ext i w <;> simp [T, g, KirbyTangle.ofDisks, KirbyTangle.disk_ring, hs, div_eq_mul_inv,
      mul_right_comm]
  · congr 1
    ext i w <;> simp [T, g, KirbyTangle.ofDisks, hd, ← mul_assoc, he]

/-! ### The undotted tangle -/

/-- **The undotted arcs join the ends which the diagram joins**: labels of the ends extend to the
tangle if and only if they extend to the diagram. -/
theorem admits_iff {α : Type*} [Nonempty α] (h : Draws D K) {x y : List α} :
    K.toTangleB.Admits x y ↔ arcLabels D x y :=
  h.admits_iff

theorem drawsClass_eraseDots {v w : FT} {F : v ⟶ w} (h : DrawsClass D F) :
    DrawsClass (KirbyReading.eraseDots D) F := by
  induction h with
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂
  | ring _ ih => rwa [KirbyReading.eraseDots_meridianCircle] at ih
  | id v => exact .id v
  | crossing v w => exact .crossing v w
  | crossingInv v w => exact .crossingInv v w
  | cup s => exact .cup s
  | cap s => exact .cap s

theorem numDots_eraseDots {p q : ℕ} (D : KirbyDiagram p q) :
    numDots (KirbyReading.eraseDots D) = 0 := by
  induction D with
  | comp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => simp [KirbyReading.eraseDots, numDots, ih₁, ih₂]
  | ring n =>
    simp [KirbyReading.eraseDots, KirbyDiagram.meridianCircle, numDots, numDots_strands]
  | _ => rfl

theorem isMember_iff {K : KirbyTangle a c 0} {v w : FT} {F : v ⟶ w} :
    FT.IsMember F K.eraseDots ↔ FT.IsMember F K.toFramedTangleB :=
  ⟨fun h => h.of_freeEndIsotopic
    K.isReparam_eraseDots.symm.fixedEndIsotopic.isotopic.freeEndIsotopic, isMember_eraseDots⟩

/-- **Every class of framed tangles is drawn by a diagram without dotted unknots.** -/
theorem exists_draws {v w : List Bool} (F : FT.of v ⟶ FT.of w) :
    ∃ (D : KirbyDiagram v.length w.length) (a c : ℕ) (K : KirbyTangle a c 0),
      Draws D K ∧ FT.IsMember F K.toFramedTangleB := by
  obtain ⟨f, rfl⟩ := FT.exists_classFunctor_map_eq (v := RibbonCat.ofList v)
    (w := RibbonCat.ofList w) F
  obtain ⟨_, _, D, rfl, rfl, h⟩ := KirbyReading.exists_draws f
  obtain ⟨a, c, m, K, hD, -, hK⟩ := (drawsClass_eraseDots h).exists_draws
  obtain rfl : 0 = m := (numDots_eraseDots D).symm.trans hD.numDots_eq
  exact ⟨_, a, c, K, hD, isMember_iff.1 hK⟩

/-- **Every diagram draws a Kirby tangle.** -/
theorem exists_kirbyTangle (D : KirbyDiagram p q) :
    ∃ (a c m : ℕ) (K : KirbyTangle a c m), Draws D K := by
  obtain ⟨v, w, F, hF⟩ := exists_drawsBetween D
  obtain ⟨a, c, m, K, hK, -⟩ := hF.exists_draws
  exact ⟨a, c, m, K, hK⟩

/-- **Every Kirby tangle without dotted unknots is isotopic to one that is drawn by a diagram.** -/
theorem exists_diagram (K : KirbyTangle a c 0) :
    ∃ (p q : ℕ) (D : KirbyDiagram p q) (K' : KirbyTangle a c 0),
      Draws D K' ∧ K.toFramedTangleB.FreeEndIsotopic K'.toFramedTangleB := by
  have hK := FramedHom.isClassOf_mk K.toFramedTangleB ⟨rfl, rfl⟩
  obtain ⟨D, _, _, K', hD, hK'⟩ := exists_draws (FramedHom.mk K.toFramedTangleB ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hK' hK
  exact ⟨_, _, D, K', hD, FramedHom.IsClassOf.freeEndIsotopic hK hK'⟩

/-- **Isotopic Kirby tangles may have different diagrams**: two strands that cross twice are
isotopic to parallel strands, but are not drawn as such. -/
theorem exists_freeEndIsotopic_not_draws : ∃ (a c : ℕ) (K K' : KirbyTangle a c 0),
    K.toFramedTangleB.FreeEndIsotopic K'.toFramedTangleB ∧ Draws (KirbyDiagram.id 2) K ∧
      ¬ Draws (KirbyDiagram.id 2) K' := by
  have h := (DrawsClass.crossing [true] [true]).comp (.crossingInv [true] [true])
  rw [Iso.hom_inv_id] at h
  obtain ⟨a, c, m, K, hD, -, hK⟩ := (DrawsClass.id [true, true]).exists_draws
  obtain ⟨a', c', m', K', hD', -, hK'⟩ := h.exists_draws
  obtain rfl : 0 = m := hD.numDots_eq
  obtain rfl : 0 = m' := hD'.numDots_eq
  rw [isMember_iff] at hK hK'
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hK' hK
  refine ⟨_, _, K, K', FramedHom.IsClassOf.freeEndIsotopic hK hK', hD, fun h => ?_⟩
  have e := h.encard_crossings.symm.trans hD'.encard_crossings
  simp [numCrossings] at e

/-- **A diagram draws one framed tangle** when the dots are erased, up to isotopy and the directions
of the components. -/
theorem exists_freeEndIsotopic (h : Draws D K) (h' : Draws D K') :
    ∃ s r, (K.eraseDots.reverse s r).FreeEndIsotopic K'.eraseDots := by
  obtain ⟨v, w, F, F', hF, hs, hK⟩ := h.exists_drawsClass
  obtain ⟨v', w', G, G', hG, hs', hK'⟩ := h'.exists_drawsClass
  have h := (hs.symm.trans (hF.hasSameFraming hG)).trans hs'
  obtain ⟨s, r, hr⟩ := h.exists_isClassOf_reverse hK
  exact ⟨s, r, FramedHom.IsClassOf.freeEndIsotopic hr hK'⟩

theorem exists_isMember_reverse {K : KirbyTangle a c 0} (h : Draws D K) {v w : FT} {F : v ⟶ w}
    (hF : DrawsClass D F) : ∃ s r, FT.IsMember F (K.toFramedTangleB.reverse s r) := by
  obtain ⟨_, _, G, G', hG, hs, hK⟩ := h.exists_drawsClass
  exact (hs.symm.trans (hG.hasSameFraming hF)).exists_isClassOf_reverse (isMember_iff.1 hK)

theorem eraseDots_eq_self {p q : ℕ} {D : KirbyDiagram p q} (h : numDots D = 0) :
    KirbyReading.eraseDots D = D := by
  induction D with
  | comp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [numDots, Nat.add_eq_zero_iff] at h
    simp only [KirbyReading.eraseDots, ih₁ h.1, ih₂ h.2]
  | ring n => simp [numDots] at h
  | _ => rfl

/-- A diagram without dotted unknots is read off from every Kirby tangle which it draws. -/
theorem isReadAs {K : KirbyTangle a c 0} (h : Draws D K) :
    KirbyReading.IsReadAs K.toFramedTangleB (KirbyTangleCat.homMk D) := by
  obtain ⟨v, w, F, F', hF, -, -⟩ := h.exists_drawsClass
  obtain ⟨s, r, hr⟩ := exists_isMember_reverse h hF
  obtain ⟨f, rfl, hv, hw, hf⟩ := KirbyReading.exists_reading_eraseDots hF
  rw [eraseDots_eq_self h.numDots_eq] at hf
  have e : (K.toFramedTangleB.reverse s r).reverse s r = K.toFramedTangleB :=
    FramedTangleB.ext_of (TangleB.reverse_reverse _ s r)
      (fun i t => congrArg (K.arcFrame i) (revParam_revParam _ t))
      fun j t => congrArg (K.circleFrame j) (negParam_negParam _ t)
  rw [← e]
  exact KirbyReading.IsReadAs.reverse ⟨_, _, f, hv, hw, hr, hf⟩ s r

/-- **Two diagrams which draw the same Kirby tangle without dotted unknots are related by a
2-deformation.** -/
theorem twoDeformation {E : KirbyDiagram p q} {K : KirbyTangle a c 0} (hD : Draws D K)
    (hE : Draws E K) : KirbyDiagram.TwoDeformation D E :=
  Quotient.exact ((isReadAs hD).eq (isReadAs hE))

/-! ### Single diagrams -/

/-- **Parallel strands draw vertical strands**: the identity of `k` ends is drawn as the product of
the ends with an interval. -/
theorem freeEndIsotopic_strands {v : List Bool} {K : KirbyTangle v.length 0 0}
    (h : Draws (KirbyDiagram.id v.length) K) :
    ∃ s r, (K.toFramedTangleB.reverse s r).FreeEndIsotopic (FramedTangleB.strands v) := by
  obtain ⟨s, r, hr⟩ := exists_isMember_reverse h (DrawsClass.id v)
  exact ⟨s, r, FramedHom.IsClassOf.freeEndIsotopic hr (FramedHom.isClassOf_mk _ _)⟩

/-- **In a crossing the strand from the bottom left passes in front**, in all directions of the
strands. -/
theorem freeEndIsotopic_crossing {K : KirbyTangle 2 0 0} (h : Draws (KirbyDiagram.crossing 1 1) K) :
    ∃ s r, (K.toFramedTangleB.reverse s r).FreeEndIsotopic
      (FramedTangleB.crossing true true true) := by
  obtain ⟨s, r, hr⟩ := exists_isMember_reverse h (DrawsClass.crossing [false] [false])
  exact ⟨s, r, FramedHom.IsClassOf.freeEndIsotopic hr
    (FramedRibbonSanity.isClassOf_braiding_hom false false)⟩

/-- A crossing does not draw the opposite crossing. -/
theorem not_isMember_inv {K : KirbyTangle a c 0} (h : Draws (KirbyDiagram.crossing 1 1) K)
    (s : Bool) : ¬ FT.IsMember (β_ (FT.of [s]) (FT.of [s])).inv K.toFramedTangleB := by
  intro hK
  obtain ⟨t, r, hr⟩ := exists_isMember_reverse h (DrawsClass.crossing [s] [s])
  have hT := FramedRibbonSanity.isClassOf_braiding_hom s s
  obtain ⟨r', hr'⟩ := (FramedHom.hasSameFraming_of_isClassOf_reverse hK
    hr).symm.exists_isClassOf_reverse_circles hT
  rw [Subsingleton.elim r' fun _ => false, FramedTangleB.reverse_false] at hr'
  exact FramedRibbonSanity.braiding_hom_ne_inv s (FramedHom.IsClassOf.eq hT hr')

/-- **A curl draws a full twist**: components have the blackboard framing. -/
theorem freeEndIsotopic_kinkLeft {K : KirbyTangle 1 0 0} (h : Draws KirbyDiagram.kinkLeft K) :
    ∃ s r, (K.toFramedTangleB.reverse s r).FreeEndIsotopic FramedTangleB.fullTwist := by
  have h₁ : DrawsClass (KirbyDiagram.cup.tensor (KirbyDiagram.id 1))
      ((FramedHom.cup false : FT.of [] ⟶ FT.of [false, true]) ⊗ₘ 𝟙 (FT.of [true])) :=
    .tensor (.cup false) (.id [true])
  have h₂ : DrawsClass ((KirbyDiagram.id 1).tensor (KirbyDiagram.crossing 1 1))
      (𝟙 (FT.of [false]) ⊗ₘ (β_ (FT.of [true]) (FT.of [true])).hom) :=
    .tensor (.id [false]) (.crossing [true] [true])
  have h₃ : DrawsClass (KirbyDiagram.cap.tensor (KirbyDiagram.id 1))
      ((FramedHom.cap true : FT.of [false, true] ⟶ FT.of []) ⊗ₘ 𝟙 (FT.of [true])) :=
    .tensor (.cap true) (.id [true])
  obtain ⟨s, r, hr⟩ := exists_isMember_reverse h
    (F := FT.fullTwist) (FT.leftCurl_eq_fullTwist ▸ h₁.comp (h₂.comp h₃))
  exact ⟨s, r, FramedHom.IsClassOf.freeEndIsotopic hr ⟨_, rfl⟩⟩

/-! ### Numbers and parameters -/

/-- **The numbers and the parameters of the components do not matter**: a diagram that draws a Kirby
tangle draws it with any numbers and parameters of the strands, and with the disks in any order. -/
theorem draws_of_isReparam (h : Draws D K) (hK : K.toFramedTangleB.IsReparam K'.toFramedTangleB)
    (hd : range K.disk = range K'.disk) : Draws D K' :=
  h.planarIsotopy ⟨K, fun _ => K, KirbyDrawing.isRescaling_refl _,
    FramedTangleB.isSmoothFamily_const _, fun i => (K.areSpanningDisks.1 i).comp contDiff_snd,
    fun _ => KirbyDrawing.hasRegularProjection_of_draws h, .refl _, rfl, hK, hd⟩

/-- The framed tangle `T` with its arcs numbered by `σ`. -/
def renumber (T : FramedTangleB a c) (σ : Equiv.Perm (Fin a)) : FramedTangleB a c where
  toTangleB :=
    { T.toTangleB with
      arc := fun i => T.arc (σ i)
      arc_contDiff := fun i => T.arc_contDiff (σ i)
      arc_deriv_ne_zero := fun i => T.arc_deriv_ne_zero (σ i)
      arc_injective := fun i i' t ht t' ht' h =>
        (T.arc_injective (σ i) (σ i') t ht t' ht' h).imp_left (σ.injective ·)
      arc_ne_circle := fun i => T.arc_ne_circle (σ i)
      arc_mem_openBox := fun i => T.arc_mem_openBox (σ i)
      arc_zero_mem := fun i => T.arc_zero_mem (σ i)
      arc_one_mem := fun i => T.arc_one_mem (σ i) }
  arcFrame i := T.arcFrame (σ i)
  circleFrame := T.circleFrame
  arcFrame_not_tangent i := T.arcFrame_not_tangent (σ i)
  arcFrame_zero i := T.arcFrame_zero (σ i)
  arcFrame_one i := T.arcFrame_one (σ i)
  arcFrame_contDiff i := T.arcFrame_contDiff (σ i)
  circleFrame_not_tangent := T.circleFrame_not_tangent
  circleFrame_periodic := T.circleFrame_periodic
  circleFrame_contDiff := T.circleFrame_contDiff

theorem isReparam_renumber (T : FramedTangleB a c) (σ : Equiv.Perm (Fin a)) :
    T.IsReparam (renumber T σ) :=
  ⟨σ.symm, .refl _, fun _ t => t, fun _ t => t, ⟨rfl, rfl, fun i => ⟨isIncrDiffeo_id, rfl, rfl,
    fun t _ => congrArg (T.arc · t) (σ.apply_symm_apply i)⟩,
    fun _ => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩,
    fun i t _ => congrArg (T.arcFrame · t) (σ.apply_symm_apply i), fun _ _ => rfl⟩

/-- **Parallel strands may be numbered from right to left.** -/
theorem exists_draws_id_two : ∃ K : KirbyTangle 2 0 0, Draws (KirbyDiagram.id 2) K ∧
    (K.arc 0 0).2.2 = (K.arc 1 0).2.2 ∧ (K.arc 1 0).1 < (K.arc 0 0).1 := by
  let S := FramedTangleB.strands [false, false]
  let K (σ : Equiv.Perm (Fin 2)) : KirbyTangle 2 0 0 := .ofDisks (renumber S σ) (fun i => i.elim0)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hS (i : Fin 2) : S.arc i 0 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (strands_arc_zero [false, false] i).trans (by fin_cases i <;> rfl)
  refine ⟨K (Equiv.swap 0 1), draws_of_isReparam (K := K (.refl _)) (.id [false, false] rfl)
    (isReparam_renumber S _) rfl, ?_, ?_⟩
  · show (S.arc 1 0).2.2 = (S.arc 0 0).2.2
    rw [hS, hS]
  · show (S.arc 0 0).1 < (S.arc 1 0).1
    rw [hS, hS]
    norm_num

end StatementNotions.DrawnTangleSanity

end
