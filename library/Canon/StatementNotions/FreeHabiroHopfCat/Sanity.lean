/-
Tests for the free braided monoidal category on a Habiro Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.Lemmas.CategoryTheory.PROB.Universal
import Canon.Lemmas.FurtherTheory.BPHopf.QuadraticForm
import Canon.Lemmas.FurtherTheory.HabiroHopf.OfBP
import Canon.Lemmas.FurtherTheory.HabiroHopf.Universal
import Canon.Lemmas.StatementNotions.HabiroHopf.Image
import Canon.Lemmas.StatementNotions.HabiroHopf.Orientation
import Canon.StatementNotions.FreeHabiroHopf.Sanity
import Canon.StatementNotions.FreeHabiroHopfCat
import Canon.StatementNotions.HabiroHopf.Sanity

/-!
# Tests for the free braided monoidal category on a Habiro Hopf algebra

Morphisms between the tensor powers of an object satisfy the relations exactly when they are the
structure morphisms of a Habiro Hopf algebra, and the Hopf algebra and the ribbon element determine
the others.

Two models are computed.  The pairs of elements of a group, among relations, have a braiding that is
not symmetric; there the square of the antipode conjugates by the commutator, as the right-hand side
of `(h9)` does and as it does not with the other crossing, and the ribbon element cannot be
exchanged with its inverse.  The functions on a finite abelian group with a quadratic form are a
model among vector spaces.  The relations hold in every factorizable, anomaly-free BP Hopf algebra.

The words of one letter make the generator a Habiro Hopf algebra, hence a BP Hopf algebra, and
braided monoidal functors from the category are the Habiro Hopf algebras of their targets.  So words
are equal in it exactly when they have the same value in each of these.  The product is not
commutative, the crossing is not symmetric, and three axioms, read literally, do not follow.  The further
relations of the source for the copairing do follow.
-/

noncomputable section

open CategoryTheory MonoidalCategory PROB PROB.Presented BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj TensorProduct

namespace StatementNotions.FreeHabiroHopfCatSanity

open FreeHabiroHopfCat

/-- **The objects are the tensor powers of the generator**, each once. -/
theorem gen_powers (n : ℕ) :
    (⟨n⟩ : FreeHabiroHopfCat) ⊗ gen = ⟨n + 1⟩ ∧ (𝟙_ FreeHabiroHopfCat).rank = 0 ∧
      ((⟨n⟩ : FreeHabiroHopfCat) = gen ↔ n = 1) :=
  ⟨rfl, rfl, ⟨fun h => congrArg Rank.rank h, fun h => h ▸ rfl⟩⟩

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}

variable (X) in
/-- Values of the generators, morphisms between the tensor powers of `X`. -/
abbrev Values : Type _ :=
  ∀ a b : ℕ, Op a b → (tpow X a ⟶ tpow X b)

/-- The relations hold for the values `I`. -/
def Satisfies (I : Values X) : Prop :=
  ∀ a b f g, Relation a b f g → Word.interp X I f = Word.interp X I g

/-- Product, unit, coproduct, counit and antipode have the same values. -/
def SameHopf (I J : Values X) : Prop :=
  I 2 1 .mul = J 2 1 .mul ∧ I 0 1 .unit = J 0 1 .unit ∧ I 1 2 .comul = J 1 2 .comul ∧
    I 1 0 .counit = J 1 0 .counit ∧ I 1 1 .antipode = J 1 1 .antipode

/-- Product, unit, coproduct, counit and antipode have those of the Hopf algebra `H` as values. -/
def IsHopfValue (H : HopfObj X) (I : Values X) : Prop :=
  I 2 1 .mul = (λ_ X).hom ▷ X ≫ μ[X] ≫ (λ_ X).inv ∧ I 0 1 .unit = η[X] ≫ (λ_ X).inv ∧
    I 1 2 .comul = (λ_ X).hom ≫ Δ[X] ≫ (λ_ X).inv ▷ X ∧ I 1 0 .counit = (λ_ X).hom ≫ ε[X] ∧
    I 1 1 .antipode = (λ_ X).hom ≫ 𝒮[X] ≫ (λ_ X).inv

/-- **Morphisms interpret the generators so that the relations hold exactly when they are the
structure morphisms of a Habiro Hopf algebra.** -/
theorem relation_iff (I : Values X) :
    Satisfies I ↔ ∃ A : HabiroHopfObj X, IsHopfValue A.hopf I ∧
      I 1 1 .antipodeInv = (λ_ X).hom ≫ A.antipodeInv ≫ (λ_ X).inv ∧
      I 0 2 .copairing = A.copairing ≫ (λ_ X).inv ▷ X ∧
      I 2 0 .pairing = (λ_ X).hom ▷ X ≫ A.pairing ∧
      I 0 1 .ribbon = A.ribbon ≫ (λ_ X).inv ∧ I 0 1 .ribbonInv = A.ribbonInv ≫ (λ_ X).inv := by
  constructor
  · intro (h : ∀ a b f g, Relation a b f g → Word.interp X I f = Word.interp X I g)
    obtain ⟨A, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
      HabiroHopfObj.exists_image (liftOfInterp h) habiroHopfObj
        (show (liftOfInterp h).obj gen ≅ X from λ_ X)
    refine ⟨A, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h₁]
      change I 2 1 .mul = (λ_ X).hom ▷ X ≫ ((((λ_ X).inv ⊗ₘ (λ_ X).inv) ≫ (tpowAdd X 1 1).hom) ≫
        I 2 1 .mul ≫ (λ_ X).hom) ≫ (λ_ X).inv
      simp only [tpowAdd, tpow, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      monoidal
    · rw [h₂]
      change I 0 1 .unit = (𝟙 (𝟙_ C) ≫ I 0 1 .unit ≫ (λ_ X).hom) ≫ (λ_ X).inv
      monoidal
    · rw [h₃]
      change I 1 2 .comul = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 2 .comul ≫ (tpowAdd X 1 1).inv ≫
        ((λ_ X).hom ⊗ₘ (λ_ X).hom)) ≫ (λ_ X).inv ▷ X
      simp only [tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
      monoidal
    · rw [h₄]
      change I 1 0 .counit = (λ_ X).hom ≫ (λ_ X).inv ≫ I 1 0 .counit ≫ 𝟙 (𝟙_ C)
      monoidal
    · rw [h₅]
      change I 1 1 .antipode = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 1 .antipode ≫ (λ_ X).hom) ≫
        (λ_ X).inv
      monoidal
    · rw [h₆]
      change I 1 1 .antipodeInv = (λ_ X).hom ≫ ((λ_ X).inv ≫ I 1 1 .antipodeInv ≫ (λ_ X).hom) ≫
        (λ_ X).inv
      monoidal
    · rw [h₇]
      change I 0 2 .copairing = (𝟙 (𝟙_ C) ≫ I 0 2 .copairing ≫ (tpowAdd X 1 1).inv ≫
        ((λ_ X).hom ⊗ₘ (λ_ X).hom)) ≫ (λ_ X).inv ▷ X
      simp only [tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
      monoidal
    · rw [h₈]
      change I 2 0 .pairing = (λ_ X).hom ▷ X ≫ (((λ_ X).inv ⊗ₘ (λ_ X).inv) ≫
        (tpowAdd X 1 1).hom) ≫ I 2 0 .pairing ≫ 𝟙 (𝟙_ C)
      simp only [tpowAdd, tpow, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      monoidal
    · rw [h₉]
      change I 0 1 .ribbon = (𝟙 (𝟙_ C) ≫ I 0 1 .ribbon ≫ (λ_ X).hom) ≫ (λ_ X).inv
      monoidal
    · rw [h₁₀]
      change I 0 1 .ribbonInv = (𝟙 (𝟙_ C) ≫ I 0 1 .ribbonInv ≫ (λ_ X).hom) ≫ (λ_ X).inv
      monoidal
  · rintro ⟨A, ⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉, h₁₀⟩
    have : I = A.opInterp := by
      funext a b g
      cases g <;> assumption
    rw [this]
    exact A.interp_relation

/-- A Hopf algebra is determined by its structure morphisms. -/
theorem hopf_ext (A B : HopfObj X) (hm : A.mul = B.mul) (hu : A.one = B.one)
    (hd : A.comul = B.comul) (he : A.counit = B.counit) (hS : A.antipode = B.antipode) : A = B := by
  rcases A with @⟨@⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _, _, _⟩, _, _, _⟩
  rcases B with @⟨@⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, _, _, _, _⟩, _, _, _⟩
  dsimp at hm hu hd he hS
  subst hm hu hd he hS
  rfl

/-- **The Hopf algebra and the ribbon element determine the values of the other generators.** -/
theorem interpretation_eq {I J : Values X} (hI : Satisfies I) (hJ : Satisfies J)
    (hm : I 2 1 .mul = J 2 1 .mul) (hu : I 0 1 .unit = J 0 1 .unit)
    (hd : I 1 2 .comul = J 1 2 .comul) (he : I 1 0 .counit = J 1 0 .counit)
    (hS : I 1 1 .antipode = J 1 1 .antipode) (hv : I 0 1 .ribbon = J 0 1 .ribbon) : I = J := by
  obtain ⟨A, ⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉, h₁₀⟩ := (relation_iff I).1 hI
  obtain ⟨B, ⟨k₁, k₂, k₃, k₄, k₅⟩, k₆, k₇, k₈, k₉, k₁₀⟩ := (relation_iff J).1 hJ
  have : A = B := by
    refine HabiroHopfSanity.eq_of_ribbon_eq A B (hopf_ext _ _ ?_ ?_ ?_ ?_ ?_) ?_
    · exact (cancel_mono (λ_ X).inv).1
        ((cancel_epi ((λ_ X).hom ▷ X)).1 (h₁.symm.trans (hm.trans k₁)))
    · exact (cancel_mono (λ_ X).inv).1 (h₂.symm.trans (hu.trans k₂))
    · exact (cancel_mono ((λ_ X).inv ▷ X)).1
        ((cancel_epi (λ_ X).hom).1 (h₃.symm.trans (hd.trans k₃)))
    · exact (cancel_epi (λ_ X).hom).1 (h₄.symm.trans (he.trans k₄))
    · exact (cancel_mono (λ_ X).inv).1 ((cancel_epi (λ_ X).hom).1 (h₅.symm.trans (hS.trans k₅)))
    · exact (cancel_mono (λ_ X).inv).1 (h₉.symm.trans (hv.trans k₉))
  subst this
  funext a b g
  cases g
  exacts [hm, hu, hd, he, hS, h₆.trans k₆.symm, h₇.trans k₇.symm, h₈.trans k₈.symm, hv,
    h₁₀.trans k₁₀.symm]

end

/-! ### Models -/

section Pairs

variable (G : Type) [Group G]

/-- The values of the generators on the pairs of elements of a group, relations between crossed
sets. -/
def pairs : Values (CrossedSetRel.pairs G) :=
  (pairHabiro G).opInterp

/-- **The pairs of elements of a group satisfy the relations.** -/
theorem satisfies_pairs : Satisfies (pairs G) :=
  (pairHabiro G).interp_relation

/-- **The Hopf algebra of pairs**: product, unit, coproduct, counit and antipode. -/
theorem pairs_hopf (x y z : G × G) :
    ((pairs G 2 1 .mul).rel ((.unit, x), y) (.unit, z) ↔
        x.1 = y.2 * y.1 * y.2⁻¹ ∧ z = (y.1, x.2 * y.2)) ∧
      ((pairs G 0 1 .unit).rel .unit (.unit, x) ↔ x.2 = 1) ∧
      ((pairs G 1 2 .comul).rel (.unit, x) ((.unit, y), z) ↔
        z.2 = x.2 ∧ y.2 = x.2 * (x.2 * z.1 * x.2⁻¹ * z.1⁻¹)⁻¹ ∧
          y.1 = x.2 * z.1 * x.2⁻¹ * z.1⁻¹ * (x.1 * z.1⁻¹) * (x.2 * z.1 * x.2⁻¹ * z.1⁻¹)⁻¹) ∧
      ((pairs G 1 0 .counit).rel (.unit, x) .unit ↔ x.1 = 1) ∧
      ((pairs G 1 1 .antipode).rel (.unit, x) (.unit, y) ↔
        y = (x.2 * x.1⁻¹ * x.2⁻¹, x.2 * x.1 * x.2⁻¹ * x.1⁻¹ * x.2⁻¹)) :=
  ⟨FreeHabiroHopfSanity.mul_value G x y z, FreeHabiroHopfSanity.one_value G x,
    FreeHabiroHopfSanity.comul_value G x y z, FreeHabiroHopfSanity.counit_value G x,
    FreeHabiroHopfSanity.antipode_value G x y⟩

/-- **The other generators on pairs**: inverse antipode, copairing, pairing and ribbon element. -/
theorem pairs_ribbon (x y : G × G) :
    ((pairs G 1 1 .antipodeInv).rel (.unit, x) (.unit, y) ↔
        x = (y.2 * y.1⁻¹ * y.2⁻¹, y.2 * y.1 * y.2⁻¹ * y.1⁻¹ * y.2⁻¹)) ∧
      ((pairs G 0 2 .copairing).rel .unit ((.unit, x), y) ↔
        x = (y.2 * y.1 * y.2⁻¹ * y.1⁻¹ * y.2⁻¹, y.2 * y.1⁻¹ * y.2⁻¹)) ∧
      ((pairs G 2 0 .pairing).rel ((.unit, x), y) .unit ↔
        y = (x.2 * x.1 * x.2⁻¹ * x.1⁻¹ * x.2⁻¹, x.2 * x.1⁻¹ * x.2⁻¹)) ∧
      ((pairs G 0 1 .ribbon).rel .unit (.unit, x) ↔ x.2 = x.1⁻¹) ∧
      ((pairs G 0 1 .ribbonInv).rel .unit (.unit, x) ↔ x.2 = x.1) :=
  ⟨FreeHabiroHopfSanity.antipodeInv_value G x y, FreeHabiroHopfSanity.copairing_value G x y,
    FreeHabiroHopfSanity.pairing_value G x y, FreeHabiroHopfSanity.ribbon_value G x,
    FreeHabiroHopfSanity.ribbonInv_value G x⟩

omit [Group G] in
variable {G} in
/-- A commutator that conjugates two elements to the pair of which it is the commutator is that of
the two elements. -/
theorem eq_commutator_of_conj [Group G] {a b c d k : G} (hk : k = d * c * d⁻¹ * c⁻¹)
    (h₁ : c = k⁻¹ * a * k) (h₂ : d = k⁻¹ * b * k) : k = b * a * b⁻¹ * a⁻¹ := by
  have ha : a = k * c * k⁻¹ := by rw [h₁]; group
  have hb : b = k * d * k⁻¹ := by rw [h₂]; group
  calc k = k * (d * c * d⁻¹ * c⁻¹) * k⁻¹ := by rw [← hk]; group
    _ = _ := by rw [ha, hb]; group

variable {G} in
/-- The word `w` sends a pair `x` to its conjugate by `k x`. -/
def Conjugates (w : Word Op 1 1) (k : G × G → G) : Prop :=
  ∀ x y : G × G, (Word.interp _ (pairs G) w).rel (.unit, x) (.unit, y) ↔
    y = (k x * x.1 * (k x)⁻¹, k x * x.2 * (k x)⁻¹)

/-- **The square of the antipode conjugates a pair by its commutator**, and so does the right-hand
side of `(h9)`.  With the inverse crossing it conjugates by the inverse of the commutator. -/
theorem antipode_square_pairs :
    Conjugates (Sw.comp Sw) (fun x : G × G => x.2 * x.1 * x.2⁻¹ * x.1⁻¹) ∧
      Conjugates ((iw.tensor ww).comp (((Word.braid 1 1).tensor iw).comp (iw.tensor pw)))
        (fun x : G × G => x.2 * x.1 * x.2⁻¹ * x.1⁻¹) ∧
      Conjugates ((iw.tensor ww).comp (((Word.braidInv 1 1).tensor iw).comp (iw.tensor pw)))
        (fun x : G × G => (x.2 * x.1 * x.2⁻¹ * x.1⁻¹)⁻¹) := by
  have h : Conjugates (Sw.comp Sw) fun x : G × G => x.2 * x.1 * x.2⁻¹ * x.1⁻¹ := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    change (((λ_ _).hom ≫ CrossedSetRel.pairAntipode ≫ (λ_ _).inv) ≫
      (λ_ _).hom ≫ CrossedSetRel.pairAntipode ≫ (λ_ _).inv).rel _ _ ↔ _
    simp [CrossedSetRel.commutator]
    rintro -
    apply Eq.congr rfl
    group
  refine ⟨h, fun x y => (iff_of_eq (congrArg (fun q => q.rel (.unit, x) (.unit, y))
    (interp_eq (pairHabiro G) (.rel .antipode_antipode)))).symm.trans (h x y), ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [inv_inv]
  change (Word.interp _ (pairHabiro G).opInterp _).rel _ _ ↔ _
  simp only [↓HabiroHopfObj.interp_braidInv_one, Word.interp, HabiroHopfObj.opInterp, tpowAdd, tpow,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  simp [pairHabiro, CrossedSetRel.smul_pairs]
  constructor
  · rintro ⟨x, y, ⟨h₁, h₂⟩, h⟩
    obtain ⟨rfl, rfl⟩ : c = x ∧ d = y := Prod.ext_iff.1 (congrArg Prod.snd h)
    have k₁ : c = (d * c * d⁻¹ * c⁻¹)⁻¹ * a * (d * c * d⁻¹ * c⁻¹) := h₁.trans (by group)
    have k₂ : d = (d * c * d⁻¹ * c⁻¹)⁻¹ * b * (d * c * d⁻¹ * c⁻¹) := h₂.trans (by group)
    have k := eq_commutator_of_conj rfl k₁ k₂
    rw [k] at k₁ k₂
    exact ⟨k₁.trans (by group), k₂.trans (by group)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, ⟨?_, ?_⟩, rfl⟩ <;> group

variable {G} in
/-- If the pairs `(h, h)` are the ribbon element of a Habiro Hopf algebra on the pairs, the group is
commutative: the two sides of `(h6)` at the pairs `(1, a b)`, `(a, 1)` and `(b, 1)`. -/
theorem mul_comm_of_ribbon (A : HabiroHopfObj (CrossedSetRel.pairs G))
    (hA : A.hopf = CrossedSetRel.pairHopf)
    (hr : ∀ h g : G, A.ribbon.rel PUnit.unit (h, g) ↔ g = h) (a b : G) : a * b = b * a := by
  have h₂ := A.ribbon_ribbonInv
  have h₅ := A.copairing_eq
  have h₆ := A.copairing_comul
  rw [hA] at h₂ h₅ h₆
  have v' : ∀ a b : G, A.ribbonInv.rel PUnit.unit (a, b) ↔ b = a⁻¹ := by
    have e : ∀ a b : G, _ := fun a b => congrArg (fun q => q.rel PUnit.unit (a, b)) h₂
    simp [CrossedSetRel.mul_eq, CrossedSetRel.one_eq, hr] at e
    refine fun a b => ⟨fun h => eq_inv_of_mul_eq_one_left ((e a (b * a)).1 ⟨b, h, rfl⟩), ?_⟩
    rintro rfl
    obtain ⟨c, h, hc⟩ := (e a 1).2 rfl
    rwa [← eq_inv_of_mul_eq_one_left hc.symm]
  have e₅ : ∀ h g h' g' : G, _ := fun h g h' g' =>
    congrArg (fun q => q.rel PUnit.unit ((h, g), (h', g'))) h₅
  simp [CrossedSetRel.mul_eq, CrossedSetRel.comul_eq, hr, v', CrossedSetRel.commutator] at e₅
  have e₆ := (copairing_insert_rel A.copairing (1, a * b) (a, 1) (b, 1)).symm.trans
    ((iff_of_eq (congrArg
      (fun q => q.rel PUnit.unit (((1 : G), a * b), ((a, (1 : G)), (b, (1 : G))))) h₆)).symm.trans
      (copairing_comul_rel _ _ _ _))
  simp [e₅, CrossedSetRel.commutator] at e₆
  obtain ⟨x, hx, y, hy, -, -, h⟩ := e₆.2 ⟨a * b, a * b, ⟨by group, by group⟩, by group, by group,
    by group⟩
  obtain rfl : x = b := mul_inv_eq_one.1 hx.symm
  obtain rfl : y = a := mul_inv_eq_one.1 hy.symm
  exact h.trans (by group)

end Pairs

/-- **The ribbon element cannot be exchanged with its inverse**: with the Hopf algebra of the pairs
over the symmetric group on three letters, and the pairs `(h, h)` as ribbon element, the other
generators have no values for which the relations hold. -/
theorem not_satisfies_of_ribbonInv :
    ¬ ∃ I : Values (CrossedSetRel.pairs (Equiv.Perm (Fin 3))),
      Satisfies I ∧ SameHopf I (pairs _) ∧ I 0 1 .ribbon = pairs _ 0 1 .ribbonInv := by
  rintro ⟨I, hI, ⟨hm, hu, hd, he, hS⟩, hv⟩
  obtain ⟨A, ⟨h₁, h₂, h₃, h₄, h₅⟩, -, -, -, h₉, -⟩ := (relation_iff I).1 hI
  have hA : A.hopf = CrossedSetRel.pairHopf := by
    refine hopf_ext _ _ ?_ ?_ ?_ ?_ ?_
    · exact (cancel_mono (λ_ _).inv).1 ((cancel_epi ((λ_ _).hom ▷ _)).1 (h₁.symm.trans hm))
    · exact (cancel_mono (λ_ _).inv).1 (h₂.symm.trans hu)
    · exact (cancel_mono ((λ_ _).inv ▷ _)).1 ((cancel_epi (λ_ _).hom).1 (h₃.symm.trans hd))
    · exact (cancel_epi (λ_ _).hom).1 (h₄.symm.trans he)
    · exact (cancel_mono (λ_ _).inv).1 ((cancel_epi (λ_ _).hom).1 (h₅.symm.trans hS))
  have hr : A.ribbon = (pairHabiro (Equiv.Perm (Fin 3))).ribbonInv :=
    (cancel_mono (λ_ _).inv).1 (h₉.symm.trans hv)
  exact absurd (mul_comm_of_ribbon A hA (fun h g => by rw [hr]; simp [pairHabiro])
    (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

section

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- **The relations hold in every factorizable, anomaly-free BP Hopf algebra**: the ribbon element
is the image of the unit under the inverse of the ribbon morphism. -/
theorem relation_bpHopfObj (B : BPHopfObj X) (hf : B.IsFactorizable) (hn : B.IsAnomalyFree) :
    ∃ I : Values X, Satisfies I ∧ IsHopfValue B.hopf I ∧
      I 0 2 .copairing = B.copairing ≫ (λ_ X).inv ▷ X ∧
      I 0 1 .ribbon = (B.hopf.one ≫ B.ribbon.inv) ≫ (λ_ X).inv ∧
      I 0 1 .ribbonInv = (B.hopf.one ≫ B.ribbon.hom) ≫ (λ_ X).inv :=
  ⟨(HabiroHopfObj.ofBP B hf hn).opInterp, (HabiroHopfObj.ofBP B hf hn).interp_relation,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end

section

open FurtherTheory AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.FiniteGroupFunctions

/-- **The functions on a finite abelian group with a quadratic form satisfy the relations** among
vector spaces, if the bicharacter is non-degenerate and the Gauss sum is a square root of the order.
The ribbon element is the inverse of the form and the copairing is its bicharacter. -/
theorem relation_functions {K : Type*} [Field K] {Γ : Type} [CommGroup Γ] [DecidableEq Γ]
    [Fintype Γ] (q : UnitQuadraticForm K Γ) (c : Kˣ) (h₁ : (c : K) ^ 2 * Fintype.card Γ = 1)
    (h₂ : ∀ y, (∀ x, q.bichar x y = 1) → y = 1) (h₃ : (c : K) * ∑ x, (q.toFun x : K) = 1) :
    letI X : ModuleCat K := ModuleCat.of K (FiniteGroupFunctions K Γ)
    ∃ I : Values X, Satisfies I ∧
      (∀ f g : FiniteGroupFunctions K Γ,
        (I 2 1 .mul).hom (((1 : K) ⊗ₜ[K] f) ⊗ₜ[K] g) = (1 : K) ⊗ₜ[K] (f * g)) ∧
      (I 0 1 .ribbon).hom (1 : K) =
        (1 : K) ⊗ₜ[K] (fun x => ((q.toFun x)⁻¹ : Kˣ) : FiniteGroupFunctions K Γ) ∧
      (I 0 2 .copairing).hom (1 : K) = ∑ x : Γ, ∑ y : Γ, (q.bichar x y : K) •
        (((1 : K) ⊗ₜ[K] (delta x : FiniteGroupFunctions K Γ)) ⊗ₜ[K]
          (delta y : FiniteGroupFunctions K Γ)) := by
  let A := HabiroHopfObj.ofBP (q.bpHopf c) ((q.contraction_eq_iff c).2 ⟨h₁, h₂⟩)
    ((q.one_ribbon_integral_iff c).2 h₃)
  refine ⟨A.opInterp, A.interp_relation, fun f g => ?_, ?_, ?_⟩
  · change (1 : K) ⊗ₜ[K] (((1 : K) • f) * g) = _
    rw [one_smul]
  · change (1 : K) ⊗ₜ[K] (((q.unit⁻¹ : (FiniteGroupFunctions K Γ)ˣ) : FiniteGroupFunctions K Γ) *
      algebraMap K (FiniteGroupFunctions K Γ) 1) = _
    rw [map_one, mul_one]
    rfl
  · change LinearMap.rTensor _ (TensorProduct.lid K _).symm.toLinearMap ((1 : K) • q.tensor) = _
    rw [one_smul, UnitQuadraticForm.tensor]
    simp

end

/-! ### The universal property -/

/-- **The generator is a Habiro Hopf algebra** in the category with its monoidal and braided
structures. -/
theorem nonempty_habiroHopfObj :
    Nonempty (@HabiroHopfObj bundle.1 bundle.2.1 bundle.2.2.1 bundle.2.2.2 gen) :=
  ⟨habiroHopfObj⟩

/-- **Its structure morphisms are the words of one letter.** -/
theorem exists_habiroHopfObj : ∃ A : HabiroHopfObj gen,
    A.hopf.mul = homMk μw ∧ A.hopf.one = homMk ηw ∧ A.hopf.comul = homMk Δw ∧
      A.hopf.counit = homMk εw ∧ A.hopf.antipode = homMk Sw ∧ A.antipodeInv = homMk S'w ∧
      A.copairing = homMk ww ∧ A.pairing = homMk pw ∧ A.ribbon = homMk vw ∧
      A.ribbonInv = homMk v'w :=
  ⟨habiroHopfObj, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Braided monoidal functors from the category are Habiro Hopf algebras**: a functor that sends
the generator to `Y` carries its structure to exactly one on `Y`, and every structure on `Y` comes
from a functor, which is unique up to monoidal isomorphism. -/
theorem functor_universal {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    {Y : D} :
    (∀ (Φ : FreeHabiroHopfCat ⥤ D) [Φ.Braided] (e : Φ.obj gen ≅ Y),
        ∃! A : HabiroHopfObj Y, CarriesHabiro Φ e habiroHopfObj A) ∧
      ∀ A : HabiroHopfObj Y, ∃ (Φ : FreeHabiroHopfCat ⥤ D) (_ : Φ.Braided) (e : Φ.obj gen ≅ Y),
        CarriesHabiro Φ e habiroHopfObj A ∧
          ∀ (Ψ : FreeHabiroHopfCat ⥤ D) [Ψ.Braided] (e' : Ψ.obj gen ≅ Y),
            CarriesHabiro Ψ e' habiroHopfObj A → ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom := by
  refine ⟨fun Φ _ e => ?_, fun A => ?_⟩
  · let := habiroHopfObj.hopf
    obtain ⟨A, h₁, h₂, h₃, h₄, h₅, -, h₇, -, h₉, -⟩ := HabiroHopfObj.exists_image Φ habiroHopfObj e
    let := A.hopf
    have h : CarriesHopf Φ e :=
      ⟨h₁ ▸ Sq.mk Φ _, h₂ ▸ Sq.mk Φ _, h₃ ▸ Sq.mk Φ _, h₄ ▸ Sq.mk Φ _, h₅ ▸ Sq.mk Φ _⟩
    have hr : Sq Φ (unitIso Φ) e habiroHopfObj.ribbon A.ribbon := h₉ ▸ Sq.mk Φ _
    refine ⟨A, ⟨h, h₇ ▸ Sq.mk Φ _, hr⟩, fun B k => ?_⟩
    obtain ⟨⟨m, u, d, c, s⟩, -, r⟩ := k
    exact HabiroHopfSanity.eq_of_ribbon_eq B A (hopf_ext _ _ (Sq.eq Φ m h.mul rfl)
      (Sq.eq Φ u h.one rfl) (Sq.eq Φ d h.comul rfl) (Sq.eq Φ c h.counit rfl)
      (Sq.eq Φ s h.antipode rfl)) (Sq.eq Φ r hr rfl)
  · obtain ⟨⟨Φ, i, e, h⟩, h'⟩ := FreeHabiroHopfSanity.universal A
    exact ⟨Φ, i, e, h, fun Ψ _ e' k => h' Φ Ψ e e' h k⟩

/-- **The ribbon axioms of a BP Hopf algebra follow**: with the Hopf algebra, the copairing and the
ribbon element of the category the generator is a factorizable, anomaly-free one. -/
theorem exists_bpHopfObj : ∃ K : BPHopfObj gen, K.hopf = habiroHopfObj.hopf ∧
    K.copairing = homMk ww ∧ K.hopf.one ≫ K.ribbon.inv = homMk vw ∧ K.IsFactorizable ∧
      K.IsAnomalyFree :=
  letI := habiroHopfObj.hopf
  ⟨habiroHopfObj.toBP, rfl, rfl, one_comp_mulL _, habiroHopfObj.isFactorizable_toBP,
    habiroHopfObj.isAnomalyFree_toBP⟩

/-- **Two words are equal in the category exactly when they have the same value in every Habiro Hopf
algebra.** -/
theorem homMk_eq_iff_interp {a b : ℕ} {f g : Word Op a b} :
    (homMk f : (⟨a⟩ : FreeHabiroHopfCat) ⟶ ⟨b⟩) = homMk g ↔
      ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] (X : C)
        (A : HabiroHopfObj X), Word.interp X A.opInterp f = Word.interp X A.opInterp g := by
  refine ⟨fun h C _ _ _ X A => interp_eq A (homMk_eq_iff.1 h), fun h => ?_⟩
  obtain ⟨φ, -⟩ := (CarriesHabiro.refl habiroHopfObj).exists_iso
  have e : ∀ w : Word Op a b, (homMk w : (⟨a⟩ : FreeHabiroHopfCat) ⟶ ⟨b⟩) =
      φ.inv.app ⟨a⟩ ≫ Word.interp gen habiroHopfObj.opInterp w ≫ φ.hom.app ⟨b⟩ := fun w =>
    (Iso.inv_hom_id_app_assoc φ _ _).symm.trans
      (congrArg (φ.inv.app ⟨a⟩ ≫ ·) (φ.hom.naturality (homMk w)).symm)
  rw [e f, e g, h]

/-! ### What follows from the axioms -/

/-- **The further relations of the source follow**: the coproduct of the left leg of the copairing,
the counit on either leg, and the product of the legs, which is the square of the ribbon element. -/
theorem copairing_relations :
    (homMk (ww.comp (Δw.tensor iw)) : (⟨0⟩ : FreeHabiroHopfCat) ⟶ ⟨3⟩) =
        homMk (ww.comp (((iw.tensor ww).tensor iw).comp (iw.tensor (iw.tensor μw)))) ∧
      (homMk (ww.comp (εw.tensor iw)) : (⟨0⟩ : FreeHabiroHopfCat) ⟶ ⟨1⟩) = homMk ηw ∧
      (homMk (ww.comp (iw.tensor εw)) : (⟨0⟩ : FreeHabiroHopfCat) ⟶ ⟨1⟩) = homMk ηw ∧
      (homMk (ww.comp μw) : (⟨0⟩ : FreeHabiroHopfCat) ⟶ ⟨1⟩) =
        homMk ((vw.tensor vw).comp μw) := by
  obtain ⟨h, h₁, h₂, -⟩ := FreeHabiroHopfSanity.copairing_relations
  have h₃ := FreeHabiroHopfSanity.copairing_mul.1
  rw [Presented.rightUnitor_eq, Presented.associator_eq, Presented.associator_eq,
    Presented.associator_eq] at h
  rw [Presented.leftUnitor_eq] at h₁ h₃
  rw [Presented.rightUnitor_eq] at h₂
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl] at h h₁ h₂ h₃
  erw [Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp,
    Category.id_comp] at h
  erw [Category.comp_id] at h₁ h₂
  erw [Category.id_comp] at h₃
  exact ⟨h, h₁, h₂, h₃⟩

/-! ### What does not follow from the axioms -/

/-- **The braiding is not symmetric**: the crossing of two generators is not its inverse. -/
theorem crossing_ne_inverse : (β_ gen gen).hom ≠ (β_ gen gen).inv := fun h =>
  braid_not_congr_braidInv (homMk_eq_iff.1 h)

/-- **The product is not commutative.** -/
theorem mul_ne_braided : (homMk ((Word.braid 1 1).comp μw) : (⟨2⟩ : FreeHabiroHopfCat) ⟶ ⟨1⟩) ≠
    homMk μw := fun h =>
  mul_not_comm (homMk_eq_iff.1 h)

/-- In `(h0)` the last crossing is the inverse one. -/
theorem cocommutative_orientation :
    ¬ Congr Relation (splitWord.comp (adjointWord.tensor iw))
      ((Δw.tensor iw).comp ((iw.tensor adjointWord).comp (Word.braid 1 1))) :=
  cocommutative_braid_not_congr

/-- In `(h5)` the coproduct is that of the ribbon element and not of its inverse. -/
theorem copairing_orientation :
    ¬ Congr Relation ww
      (v'w.comp (Δw.comp (((vw.tensor iw).comp μw).tensor ((iw.tensor vw).comp μw)))) :=
  copairing_exchange_not_congr

/-- In `(h9)` the crossing is not the inverse one. -/
theorem antipode_orientation :
    ¬ Congr Relation (Sw.comp Sw)
      ((iw.tensor ww).comp (((Word.braidInv 1 1).tensor iw).comp (iw.tensor pw))) :=
  antipode_braidInv_not_congr

end StatementNotions.FreeHabiroHopfCatSanity

end
