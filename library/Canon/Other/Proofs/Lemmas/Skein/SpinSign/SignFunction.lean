import Canon.Other.Proofs.Lemmas.Algebra.SymmetricCocycle
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Degree
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A multiplicative sign of framed links

A sign function of framed links is kept by isotopies and trivial circles and changes sign at every
Kauffman triple; with the weights of links it gives a linear form on the skein module at `A = 1`.
From sets of signs with this behaviour that are `{1}` on the empty link we build a sign function
that is multiplicative on disjoint unions. The sets are singletons in degree one, since this
property only depends on the degree. Adding a fixed knot of the same degree extends the sign to
all links, and the failure of this extension to be multiplicative is a symmetric cocycle of the
degrees with values in the divisible group of units of `ℂ`, hence a coboundary.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] in
lemma isDisjointUnion_symm {L P U : FramedLink I M} (h : FramedLink.IsDisjointUnion L P U) :
    FramedLink.IsDisjointUnion P L U :=
  ⟨h.1.symm, h.2.trans (union_comm _ _)⟩

/-- A sign function is kept by isotopies and trivial circles and changes sign at each Kauffman
triple. -/
structure IsSignFunction (o : ManifoldOrientation I M) (e : FramedLink I M → ℂ) : Prop where
  isotopic : ∀ L L', L.IsIsotopic L' → e L = e L'
  triple : ∀ L LA LB, IsKauffmanTriple o L LA LB → e LA = -e L ∧ e LB = -e L
  circle : ∀ L L', IsTrivialCircleExtension o L L' → e L' = e L

variable [T2Space M] [PathConnectedSpace M] (x₀ : M)

include x₀ in
/-- A sign function with the weights is a linear form on the skein module at `A = 1`. -/
lemma IsSignFunction.exists_form {e : FramedLink I M → ℂ} (he : IsSignFunction o e) :
    ∃ F : SkeinModule o ℂ 1 →ₗ[ℂ] ℂ, ∀ L, F (SkeinModule.mk o ℂ 1 L) = componentWeight L * e L := by
  refine ⟨SkeinModule.lift (fun L => componentWeight L * e L)
    (fun L L' h => by
      rw [he.isotopic L L' (.rel _ _ h), (modTwoDegree_of_isIsotopic (x₀ := x₀) (.rel _ _ h)).2])
    (fun L LA LB h => ?_) (fun L L' h => ?_), fun L => SkeinModule.lift_mk ..⟩
  · obtain ⟨-, -, hsum⟩ := modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h
    obtain ⟨hA, hB⟩ := he.triple L LA LB h
    simp only [hA, hB, Units.val_one, inv_one, one_smul]
    linear_combination (e L) * hsum
  · rw [he.circle L L' h, (modTwoDegree_of_isTrivialCircleExtension (x₀ := x₀) h).2]
    simp only [Units.val_one, inv_one, one_pow, smul_eq_mul]
    ring

include x₀ in
/-- The value of a sign function on a disjoint union only depends on the isotopy classes of the
parts. -/
lemma IsSignFunction.union_congr (hE : finrank ℝ E = 3) {e : FramedLink I M → ℂ}
    (he : IsSignFunction o e) {L L' P P' U U' : FramedLink I M} (hL : L.IsIsotopic L')
    (hP : P.IsIsotopic P') (hU : FramedLink.IsDisjointUnion L P U)
    (hU' : FramedLink.IsDisjointUnion L' P' U') : e U = e U' := by
  obtain ⟨F, hF⟩ := he.exists_form x₀
  obtain ⟨μ, hμ, -⟩ := exists_isUnionProduct (R := ℂ) (A := 1) o hE (by simp)
  have hw : componentWeight U = componentWeight U' := by
    rw [(modTwoDegree_of_isDisjointUnion (x₀ := x₀) hU).2, (modTwoDegree_of_isDisjointUnion (x₀ := x₀) hU').2,
      (modTwoDegree_of_isIsotopic (x₀ := x₀) hL).2, (modTwoDegree_of_isIsotopic (x₀ := x₀) hP).2]
  have hcls : SkeinModule.mk o ℂ 1 U = SkeinModule.mk o ℂ 1 U' := by
    rw [← hμ L P U hU, ← hμ L' P' U' hU', SkeinModule.mk_eq_mk_of_isIsotopic hL,
      SkeinModule.mk_eq_mk_of_isIsotopic hP]
  have h := congrArg F hcls
  rw [hF, hF, hw] at h
  exact mul_left_cancel₀ (componentWeight_ne_zero U') h

omit [PathConnectedSpace M] in
/-- A link has a disjoint union with an isotopic copy of a given link. -/
lemma exists_isDisjointUnion (hE : finrank ℝ E = 3) (L P : FramedLink I M) :
    ∃ P' U, P.IsIsotopic P' ∧ FramedLink.IsDisjointUnion L P' U := by
  obtain ⟨P', hP, -, hd⟩ := exists_isIsotopic_avoiding hE P (fun _ : Unit => L) isOpen_univ
    (subset_univ _)
  exact ⟨P', _, hP, FramedLink.isDisjointUnion_union L P' (hd ()).symm⟩

include x₀ in
/-- Adding a fixed link turns a sign function into a sign function. -/
lemma IsSignFunction.exists_translate (hE : finrank ℝ E = 3) {e : FramedLink I M → ℂ}
    (he : IsSignFunction o e) (P : FramedLink I M) :
    ∃ e' : FramedLink I M → ℂ, IsSignFunction o e' ∧ ∀ L P' U, P.IsIsotopic P' →
      FramedLink.IsDisjointUnion L P' U → e' L = e U := by
  choose P' U hP hU using fun L : FramedLink I M => exists_isDisjointUnion hE L P
  have hspec : ∀ L Q V, P.IsIsotopic Q → FramedLink.IsDisjointUnion L Q V → e (U L) = e V :=
    fun L Q V hQ hV => he.union_congr x₀ hE (.refl _)
      (.trans _ _ _ (.symm _ _ (hP L)) hQ) (hU L) hV
  refine ⟨fun L => e (U L), ⟨fun L L' h => ?_, ?_, ?_⟩, hspec⟩
  · exact he.union_congr x₀ hE h (.trans _ _ _ (.symm _ _ (hP L)) (hP L')) (hU L) (hU L')
  · rintro L LA LB ⟨φ, K, hφ, h, hA, hB⟩
    obtain ⟨Q, hQ, hd, hbox⟩ := exists_isIsotopic_avoiding_box hE P ![L, LA, LB] hφ
    have hT := isKauffmanTriple_union hφ h hA hB hbox (hd 0) (hd 1) (hd 2)
    obtain ⟨eA, eB⟩ := he.triple _ _ _ hT
    simp only [hspec L Q _ hQ (isDisjointUnion_symm (FramedLink.isDisjointUnion_union Q L (hd 0))),
      hspec LA Q _ hQ (isDisjointUnion_symm (FramedLink.isDisjointUnion_union Q LA (hd 1))),
      hspec LB Q _ hQ (isDisjointUnion_symm (FramedLink.isDisjointUnion_union Q LB (hd 2)))]
    exact ⟨eA, eB⟩
  · rintro L LO ⟨φ, hφ, h⟩
    obtain ⟨Q, hQ, hd, hbox⟩ := exists_isIsotopic_avoiding_box hE P ![L, LO] hφ
    simp only [hspec L Q _ hQ (isDisjointUnion_symm (FramedLink.isDisjointUnion_union Q L (hd 0))),
      hspec LO Q _ hQ (isDisjointUnion_symm (FramedLink.isDisjointUnion_union Q LO (hd 1)))]
    refine he.circle _ _ ⟨φ, hφ, ?_⟩
    exact (FramedLink.support_union Q L _).symm ▸ agreesWith_union h.1 hbox _ h.2

/-- The units of `ℂ` have roots of every nonzero order, so they are divisible. -/
@[instance_reducible]
def divisibleByUnitsComplex : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn a =>
    ⟨Additive.ofMul (Units.mk0 (Complex.exp (Complex.log (a.toMul : ℂ) / n)) (Complex.exp_ne_zero _)),
      Additive.toMul.injective (Units.ext (by
        show ((Units.mk0 (Complex.exp (Complex.log (a.toMul : ℂ) / n))
          (Complex.exp_ne_zero _) ^ n : ℂˣ) : ℂ) = _
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul,
          mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), Complex.exp_log (Units.ne_zero _)]))⟩

include x₀ in
/-- **A multiplicative sign.** Sets of signs kept by isotopies and trivial circles, negated at
each Kauffman triple and equal to `{1}` on the empty link give a sign function without zeros that
is multiplicative on disjoint unions. -/
theorem exists_multiplicativeSign (hE : finrank ℝ E = 3) (S : FramedLink I M → Set ℤˣ)
    (hiso : ∀ L L', L.IsIsotopic L' → S L = S L')
    (htriple : ∀ L LA LB, IsKauffmanTriple o L LA LB →
      S LA = Neg.neg '' S L ∧ S LB = Neg.neg '' S L)
    (hcircle : ∀ L L', IsTrivialCircleExtension o L L' → S L' = S L)
    (hempty : S (FramedLink.emptyLink I M) = {1}) :
    ∃ ε : FramedLink I M → ℂ, IsSignFunction o ε ∧ (∀ L, ε L ≠ 0) ∧
      (∀ L P U, FramedLink.IsDisjointUnion L P U → ε U = ε L * ε P) ∧
      ε (FramedLink.emptyLink I M) = 1 := by
  classical
  -- the signs in degree one
  have hone : ∀ L, modTwoDegree x₀ L = 1 → ∃ s, S L = {s} := by
    intro L hL
    have hneg : ∀ A : Set ℤˣ, (∃ s, Neg.neg '' A = {s}) ↔ ∃ s, A = {s} := fun A => by
      refine ⟨fun ⟨s, hs⟩ => ⟨-s, ?_⟩, fun ⟨s, hs⟩ => ⟨-s, by rw [hs, image_singleton]⟩⟩
      rw [← image_id A, ← show Neg.neg ∘ Neg.neg = (id : ℤˣ → ℤˣ) from funext neg_neg, image_comp,
        hs, image_singleton]
    have := eq_of_modTwoDegree_eq (x₀ := x₀) o hE (fun L => ∃ s, S L = {s})
      (fun L L' h => by rw [hiso L L' h])
      (fun L LA LB h => by
        rw [(htriple L LA LB h).1, (htriple L LA LB h).2]; exact ⟨propext (hneg _), propext (hneg _)⟩)
      (fun L L' h => by rw [hcircle L L' h]) (L := L) (L' := FramedLink.emptyLink I M) (by simpa)
    exact this.symm ▸ ⟨1, hempty⟩
  choose! s hs using hone
  let e₁ : FramedLink I M → ℂ := fun L => if modTwoDegree x₀ L = 1 then ((s L : ℤ) : ℂ) else 0
  have he₁ : IsSignFunction o e₁ := by
    refine ⟨fun L L' h => ?_, fun L LA LB h => ?_, fun L L' h => ?_⟩
    · simp only [e₁, ← (modTwoDegree_of_isIsotopic (x₀ := x₀) h).1]
      split_ifs with hd
      · rw [singleton_eq_singleton_iff.1 <| (hs L hd).symm.trans <| (hiso L L' h).trans
          (hs L' ((modTwoDegree_of_isIsotopic h).1.symm.trans hd))]
      · rfl
    · obtain ⟨hA, hB, -⟩ := modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h
      simp only [e₁, hA, hB]
      split_ifs with hd
      · have key : ∀ X, modTwoDegree x₀ X = 1 → S X = Neg.neg '' S L → s X = -s L := fun X hX he => by
          rw [hs X hX, hs L hd, image_singleton] at he
          exact singleton_eq_singleton_iff.1 he
        rw [key LA (hA.trans hd) (htriple L LA LB h).1, key LB (hB.trans hd) (htriple L LA LB h).2]
        simp
      · simp
    · obtain ⟨hd', -⟩ := modTwoDegree_of_isTrivialCircleExtension (x₀ := x₀) h
      simp only [e₁, hd']
      split_ifs with hd
      · rw [singleton_eq_singleton_iff.1 <|
          (hs L' (hd'.trans hd)).symm.trans <| (hcircle L L' h).trans (hs L hd)]
      · rfl
  -- a knot of each degree, and the sign of a link with such a knot added
  have hB : ∀ a, ∃ B : FramedLink I M, modTwoDegree x₀ B = a := fun a => by
    obtain ⟨g, rfl⟩ := squareClass_surjective a
    obtain ⟨K, hK, -, hg⟩ := exists_knot_disjoint hE (FramedLink.emptyLink I M) g
    exact ⟨K, by rw [modTwoDegree_eq_prod K (fun _ => g) hg]; simp [hK]⟩
  choose B hB using hB
  choose T₁ hT₁ hT₁spec using fun P => he₁.exists_translate x₀ hE P
  let ε₀ : FramedLink I M → ℂ := fun L => T₁ (B (modTwoDegree x₀ L)) L
  have hε₀ : IsSignFunction o ε₀ := by
    refine ⟨fun L L' h => ?_, fun L LA LB h => ?_, fun L L' h => ?_⟩
    · simp only [ε₀, ← (modTwoDegree_of_isIsotopic (x₀ := x₀) h).1]
      exact (hT₁ _).isotopic L L' h
    · simp only [ε₀, (modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h).1,
        (modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h).2.1]
      exact (hT₁ _).triple L LA LB h
    · simp only [ε₀, (modTwoDegree_of_isTrivialCircleExtension (x₀ := x₀) h).1]
      exact (hT₁ _).circle L L' h
  have hε₀0 : ∀ L, ε₀ L ≠ 0 := by
    intro L
    obtain ⟨Q, U, hQ, hU⟩ := exists_isDisjointUnion hE L (B (modTwoDegree x₀ L))
    simp only [ε₀, hT₁spec _ L Q U hQ hU, e₁]
    rw [if_pos (by rw [(modTwoDegree_of_isDisjointUnion hU).1, ← (modTwoDegree_of_isIsotopic hQ).1, hB,
      squareQuotient_mul_self])]
    exact Int.cast_ne_zero.2 (Units.ne_zero _)
  -- the failure to be multiplicative
  choose T₀ hT₀ hT₀spec using fun P => hε₀.exists_translate x₀ hE P
  have hsymm : ∀ L P, T₀ P L = T₀ L P := by
    intro L P
    obtain ⟨Q, U, hQ, hU⟩ := exists_isDisjointUnion hE L P
    obtain ⟨Q', U', hQ', hU'⟩ := exists_isDisjointUnion hE P L
    rw [hT₀spec P L Q U hQ hU, hT₀spec L P Q' U' hQ' hU']
    exact hε₀.union_congr x₀ hE hQ' (.symm _ _ hQ) hU (isDisjointUnion_symm hU')
  have hdep : ∀ L L' P, modTwoDegree x₀ L = modTwoDegree x₀ L' → T₀ P L / ε₀ L = T₀ P L' / ε₀ L' := by
    refine fun L L' P => eq_of_modTwoDegree_eq o hE (fun X => T₀ P X / ε₀ X)
      (fun X Y h => ?_) (fun X XA XB h => ?_) fun X Y h => ?_
    · rw [(hT₀ P).isotopic X Y h, hε₀.isotopic X Y h]
    · rw [((hT₀ P).triple X XA XB h).1, ((hT₀ P).triple X XA XB h).2, (hε₀.triple X XA XB h).1,
        (hε₀.triple X XA XB h).2]
      simp [neg_div_neg_eq]
    · rw [(hT₀ P).circle X Y h, hε₀.circle X Y h]
  let coc : SquareQuotient (FundamentalGroup M x₀) → SquareQuotient (FundamentalGroup M x₀) → ℂ :=
    fun a b => T₀ (B b) (B a) / (ε₀ (B a) * ε₀ (B b))
  have hcoc : ∀ L P, T₀ P L = coc (modTwoDegree x₀ L) (modTwoDegree x₀ P) * (ε₀ L * ε₀ P) := by
    intro L P
    have h₁ := hdep L (B (modTwoDegree x₀ L)) P (hB _).symm
    have h₂ := hdep P (B (modTwoDegree x₀ P)) (B (modTwoDegree x₀ L)) (hB _).symm
    rw [hsymm P (B (modTwoDegree x₀ L)), hsymm (B (modTwoDegree x₀ P)) (B (modTwoDegree x₀ L))] at h₂
    simp only [coc]
    field_simp [hε₀0] at h₁ h₂ ⊢
    grind
  have hcocsymm : ∀ a b, coc a b = coc b a := fun a b => by
    simp only [coc, hsymm (B a) (B b), mul_comm (ε₀ (B a))]
  have hcocU : ∀ {L P U}, FramedLink.IsDisjointUnion L P U →
      ε₀ U = coc (modTwoDegree x₀ L) (modTwoDegree x₀ P) * (ε₀ L * ε₀ P) := fun {L P U} h => by
    rw [← hcoc, hT₀spec P L P U (.refl _) h]
  have hcoc0 : ∀ a b, coc a b ≠ 0 := fun a b => by
    obtain ⟨Q, U, hQ, hU⟩ := exists_isDisjointUnion hE (B a) (B b)
    have := hcocU hU
    rw [hB, ← (modTwoDegree_of_isIsotopic hQ).1, hB] at this
    exact fun h => hε₀0 U (by rw [this, h, zero_mul])
  have hcocycle : ∀ a b c, coc a b * coc (a * b) c = coc a (b * c) * coc b c := by
    intro a b c
    obtain ⟨P, U, hP, hU⟩ := exists_isDisjointUnion hE (B a) (B b)
    obtain ⟨Q, V, hQ, hV⟩ := exists_isDisjointUnion hE U (B c)
    have hd : Disjoint P.image Q.image :=
      hV.1.mono_left (FramedLink.image_eq_union_of_isDisjointUnion hU ▸ subset_union_right)
    have hU' := FramedLink.isDisjointUnion_union P Q hd
    have hV' : FramedLink.IsDisjointUnion (B a) (P.union Q hd) V := by
      refine ⟨?_, by rw [hV.2, hU.2, hU'.2, union_assoc]⟩
      rw [FramedLink.image_eq_union_of_isDisjointUnion hU']
      exact hU.1.union_right (hV.1.mono_left (FramedLink.image_eq_union_of_isDisjointUnion hU ▸ subset_union_left))
    have e₁ := hcocU hV
    have e₂ := hcocU hV'
    rw [hcocU hU, (modTwoDegree_of_isDisjointUnion hU).1] at e₁
    rw [hcocU hU', (modTwoDegree_of_isDisjointUnion hU').1] at e₂
    rw [hB, ← (modTwoDegree_of_isIsotopic hP).1, hB, ← (modTwoDegree_of_isIsotopic hQ).1, hB] at e₁ e₂
    have := e₁.symm.trans e₂
    have h0 : ε₀ (B a) * ε₀ P * ε₀ Q ≠ 0 := by simp [hε₀0]
    exact mul_right_cancel₀ h0 (by linear_combination this)
  -- the cocycle is a coboundary
  let _ := divisibleByUnitsComplex
  obtain ⟨α, hα⟩ := exists_coboundary_of_symmetric_cocycle
    (A := Additive (SquareQuotient (FundamentalGroup M x₀))) (B := Additive ℂˣ)
    (fun a b => Additive.ofMul (Units.mk0 (coc a.toMul b.toMul) (hcoc0 _ _)))
    (fun a b => congrArg Additive.ofMul (Units.ext (hcocsymm _ _)))
    (fun a b c => congrArg Additive.ofMul (Units.ext (hcocycle _ _ _)))
  let β : SquareQuotient (FundamentalGroup M x₀) → ℂ := fun a => (α (Additive.ofMul a)).toMul
  have hβ : ∀ a b, β a * β b = coc a b * β (a * b) := fun a b =>
    congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) (hα (Additive.ofMul a) (Additive.ofMul b))
  have hβ0 : ∀ a, β a ≠ 0 := fun a => Units.ne_zero _
  let ε : FramedLink I M → ℂ := fun L => ε₀ L * β (modTwoDegree x₀ L)
  have hmul : ∀ L P U, FramedLink.IsDisjointUnion L P U → ε U = ε L * ε P := by
    intro L P U h
    simp only [ε, hcocU h, (modTwoDegree_of_isDisjointUnion (x₀ := x₀) h).1]
    linear_combination -(ε₀ L * ε₀ P) * hβ (modTwoDegree x₀ L) (modTwoDegree x₀ P)
  have hne : ∀ L, ε L ≠ 0 := fun L => mul_ne_zero (hε₀0 L) (hβ0 _)
  refine ⟨ε, ⟨fun L L' h => ?_, fun L LA LB h => ?_, fun L L' h => ?_⟩, hne, hmul, ?_⟩
  · simp only [ε, hε₀.isotopic L L' h, (modTwoDegree_of_isIsotopic (x₀ := x₀) h).1]
  · simp only [ε, (hε₀.triple L LA LB h).1, (hε₀.triple L LA LB h).2,
      (modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h).1, (modTwoDegree_of_isKauffmanTriple (x₀ := x₀) h).2.1,
      neg_mul, and_self]
  · simp only [ε, hε₀.circle L L' h, (modTwoDegree_of_isTrivialCircleExtension (x₀ := x₀) h).1]
  · have h : FramedLink.IsDisjointUnion (FramedLink.emptyLink I M) (FramedLink.emptyLink I M)
        (FramedLink.emptyLink I M) :=
      ⟨by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink], (union_self _).symm⟩
    exact mul_left_cancel₀ (hne _) ((hmul _ _ _ h).symm.trans (mul_one _).symm)

end Canon.Skein
