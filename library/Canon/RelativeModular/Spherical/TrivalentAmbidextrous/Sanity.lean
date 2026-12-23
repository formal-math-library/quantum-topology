/-
Tests of trivalent-ambidextrous pairs.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentTheta
import Canon.Lemmas.FurtherNotions.RelativeSpherical.MarkedLines
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepSpherical
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepTensorSplit
import Canon.Lemmas.RelativeModular.CyclicTwoBrick
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous

/-!
# Tests of `FurtherTheory.IsTrivalentAmbidextrous`

* Example and values: the lines indexed by the integers with the pivotal character `n ↦ (-1) ^ n`;
  those of degree not zero form a pair exactly with the multiples of the signs, and those of the
  degrees `1` and `-1`, which meet at no trivalent vertex, with all functions that agree on the two.
  The odd ones of two copies of the lines indexed by `ℤ/2` form a pair exactly with the functions
  that agree on isomorphic lines.
* Non-examples: the constant `1` for the signs; the character `2 ^ n`, for which only zero is left;
  the lines of positive degree, whose duals have negative degree; the representations of the group
  of order two in characteristic two, which are not all simple.
* Example of the source's kind: the simple weight modules of quantum `sl(2)` at a root of unity in
  the degrees that are not integral, with their modified dimension.
* Equivalence with the law for all trivalent graphs: a pair is trivalent-ambidextrous exactly when
  every trivalent graph on the sphere with colours in the class gives the same number at all the
  points at which it is cut open.
* Relation with ambidextrous traces: in a relative spherical category with simple objects in all
  generic degrees and no zero products of them, the functions of the pairs are the values at the
  identities of the ambidextrous traces.
-/

namespace FurtherTheory.TrivalentAmbidextrousSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB IntegerLines

noncomputable section

/-- The condition that a trivalent-ambidextrous pair puts on the lines at a vertex, for the pivotal
structure `P` of a character. -/
theorem mul_zpow_eq {a : ℚˣ} {P : PivotalCategoryB Line} (hP : P = pivotal a) {d : Line → ℚ}
    (h : IsTrivalentAmbidextrous ℚ nonzeroDegree d) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m + n ≠ 0) :
    d (line m) * (a : ℚ) ^ n = d (line (m + n)) ∧
      d (line n) * ((a : ℚ) ^ m)⁻¹ = d (line (m + n)) := by
  subst hP
  let _ := pivotal a
  have hc := h.cut_eq_cut (line m) (line n) (line m ⊗ line n) hm hn hmn (𝟙 _) (𝟙 _)
    ((a : ℚ) ^ n) ((a : ℚ) ^ m)⁻¹ 1 ?_ ?_ (by simp)
  · rwa [mul_one] at hc
  · refine Pointed.hom_ext ((scalar_partialTracePlus a _).trans ?_)
    simp
  · refine Pointed.hom_ext ((scalar_partialTraceMinus a _).trans ?_)
    simp

/-- Example and values. For the pivotal character `n ↦ (-1) ^ n` the lines of degree not zero form a
trivalent-ambidextrous pair with a function exactly when it is a multiple of the signs on them; its
value at the line of degree zero is arbitrary. -/
theorem isTrivalentAmbidextrous_line_iff (d : Line → ℚ) :
    (letI := pivotal (-1); IsTrivalentAmbidextrous ℚ nonzeroDegree d) ↔
      ∃ c : ℚ, ∀ V : Line, V.deg ≠ 0 → d V = c * (-1) ^ V.deg := by
  let _ := pivotal (-1)
  constructor
  · refine fun h => ⟨-d (line 1), fun V hV => ?_⟩
    by_cases h1 : 1 + V.deg = 0
    · obtain ⟨n⟩ := V
      obtain rfl : n = -1 := by dsimp only at h1; omega
      exact (h.apply_rightDual (line 1) one_ne_zero).trans (by simp)
    · obtain ⟨h2, h3⟩ := mul_zpow_eq rfl h one_ne_zero hV h1
      simp at h2 h3
      linear_combination -h3 + h2
  · rintro ⟨c, hd⟩
    refine ⟨fun V _ => Pointed.isSimple V, fun V hV => neg_ne_zero.2 hV,
      fun V hV => (hd (Vᘁ : Line) (neg_ne_zero.2 hV)).trans (by simp [hd V hV, inv_neg_one_zpow]),
      fun V W hV hW e => by rw [hd V hV, hd W hW, Pointed.deg_eq_of_iso e],
      fun V W S hV hW hS f g a b c' ha hb hc => ?_⟩
    have ha' := (scalar_partialTracePlus (-1) (f ≫ g)).symm.trans (scalar_eq_of_eq_smul ha)
    have hb' := (scalar_partialTraceMinus (-1) (f ≫ g)).symm.trans (scalar_eq_of_eq_smul hb)
    have hc' := scalar_eq_of_eq_smul hc
    rw [Pointed.scalar_comp] at ha' hb' hc'
    subst ha' hb' hc'
    rw [hd V hV, hd W hW, hd S hS]
    by_cases h : V.deg + W.deg = S.deg
    · rw [← h, zpow_add₀ (by norm_num)]
      constructor
      · simp
        ring
      · simp [inv_neg_one_zpow]
        ring
    · simp [Pointed.scalar_eq_zero f h]

/-- Value. No trivalent vertex joins three lines of the degrees `1` and `-1`, so only the invariance
under duality is left for them. -/
theorem isTrivalentAmbidextrous_line_one_iff (d : Line → ℚ) :
    (letI := pivotal (-1); IsTrivalentAmbidextrous ℚ (fun V => V.deg = 1 ∨ V.deg = -1) d) ↔
      d (line (-1)) = d (line 1) := by
  let _ := pivotal (-1)
  refine ⟨fun h => h.apply_rightDual (line 1) (Or.inl rfl), fun hd =>
    ⟨fun V _ => Pointed.isSimple V, ?_, ?_, ?_, fun V W S hV hW hS f g a b c ha hb hc => ?_⟩⟩
  · rintro V (h | h)
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg 1))
  · rintro ⟨n⟩ (h | h)
    · obtain rfl : n = 1 := h
      exact hd
    · obtain rfl : n = -1 := h
      exact hd.symm
  · rintro ⟨m⟩ ⟨n⟩ - - e
    obtain rfl : m = n := Pointed.deg_eq_of_iso e
    rfl
  · have ha' := (scalar_partialTracePlus (-1) (f ≫ g)).symm.trans (scalar_eq_of_eq_smul ha)
    have hb' := (scalar_partialTraceMinus (-1) (f ≫ g)).symm.trans (scalar_eq_of_eq_smul hb)
    have hc' := scalar_eq_of_eq_smul hc
    have hf : Pointed.scalar f = 0 := Pointed.scalar_eq_zero f fun h => by
      change V.deg + W.deg = S.deg at h
      omega
    rw [Pointed.scalar_comp, hf] at ha' hb' hc'
    simp at ha' hb' hc'
    simp [← ha', ← hb', ← hc']

open FurtherNotions.RelativeSpherical in
/-- Value. No trivalent vertex joins three odd ones of the lines in two copies, which are their own
duals, so only the invariance under isomorphism is left for them: the two copies of the odd line
have the same value. -/
theorem isTrivalentAmbidextrous_markedLine_iff (d : MarkedLine → ℚ) :
    IsTrivalentAmbidextrous ℚ (fun x : MarkedLine => x.1 = 1) d ↔
      d (MarkedLine.mk 1 0) = d (MarkedLine.mk 1 1) := by
  have hneg : ∀ x : MarkedLine, (xᘁ : MarkedLine) = x := fun x =>
    Prod.ext (ZMod.neg_eq_self_mod_two _) (ZMod.neg_eq_self_mod_two _)
  refine ⟨fun h => h.apply_eq_of_iso _ _ rfl rfl (MarkedLine.isoOfEq rfl), fun hd =>
    ⟨fun x _ => MarkedLine.isSimple x, fun x hx => (hneg x).symm ▸ hx, fun x _ => by rw [hneg],
      ?_, fun V W S hV hW hS f g a b c ha hb hc => ?_⟩⟩
  · rintro ⟨z, m⟩ ⟨z', m'⟩ (rfl : z = 1) (rfl : z' = 1) -
    fin_cases m <;> fin_cases m' <;> first | rfl | exact hd | exact hd.symm
  · have hf : f = 0 := MarkedLine.hom_eq_zero (fun h => by
      change V.1 + W.1 = S.1 at h
      rw [hV, hW, hS] at h
      exact absurd h (by decide)) f
    have hz : ∀ {x : MarkedLine} {r : ℚ}, (0 : x ⟶ x) = r • 𝟙 x → r = 0 := fun {x r} h =>
      (MarkedLine.isSimple x).1 ((h.symm.trans (zero_smul ℚ (𝟙 x)).symm))
    subst hf
    rw [hz (Eq.trans (by simp [partialTracePlus]) ha),
      hz (Eq.trans (by simp [partialTraceMinus]) hb), hz (Eq.trans (by simp) hc)]
    simp

/-- Non-example. The constant `1` is not trivalent-ambidextrous for the signs, although it is
invariant under isomorphism and duality. -/
theorem not_isTrivalentAmbidextrous_one :
    ¬(letI := pivotal (-1)
      IsTrivalentAmbidextrous ℚ nonzeroDegree fun _ => 1) := fun h => by
  obtain ⟨c, hc⟩ := (isTrivalentAmbidextrous_line_iff _).1 h
  have h1 := hc (line 1) one_ne_zero
  have h2 := hc (line 2) two_ne_zero
  norm_num at h1 h2
  linarith

/-- Non-example. With the pivotal character `n ↦ 2 ^ n`, for which the two dimensions of a line
differ, only zero is trivalent-ambidextrous. -/
theorem apply_line_eq_zero {P : PivotalCategoryB Line} (hP : P = pivotal (Units.mk0 2 two_ne_zero))
    {d : Line → ℚ} (h : IsTrivalentAmbidextrous ℚ nonzeroDegree d) {n : ℤ} (hn : n ≠ 0) :
    d (line n) = 0 := by
  obtain ⟨h2, h3⟩ := mul_zpow_eq hP h hn hn (by omega)
  by_contra h0
  have h4 := mul_left_cancel₀ h0 (h2.trans h3.symm)
  rw [Units.val_mk0, ← zpow_neg, zpow_right_inj₀ two_pos (by norm_num)] at h4
  omega

/-- Non-example. The lines of positive degree are not closed under duals. -/
theorem not_isTrivalentAmbidextrous_pos (d : Line → ℚ) :
    ¬(letI := pivotal (-1)
      IsTrivalentAmbidextrous ℚ (fun V : Line => 0 < V.deg) d) := fun h => by
  let _ := pivotal (-1)
  have h1 : (0 : ℤ) < -1 := h.rightDual_mem (line 1) one_pos
  omega

open RelativeModular in
/-- Non-example. The regular representation of the group of order two in characteristic two is not
simple, so the representations of this group are no class of a pair. -/
theorem not_isTrivalentAmbidextrous_rep (d : CyclicTwo.Rep → ZMod 2) :
    ¬(letI := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2
        (Hopf.isInvolutory_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
      IsTrivalentAmbidextrous (ZMod 2) (⊤ : ObjectProperty CyclicTwo.Rep) d) := fun h => by
  let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2
    (Hopf.isInvolutory_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
  have h1 := LinearMap.congr_fun
    (CyclicTwo.rho_gen_of_isSimple (h.isSimple CyclicTwo.regular trivial)) (1 : CyclicTwo.Alg)
  have h2 : CyclicTwo.gen = 1 := (mul_one CyclicTwo.gen).symm.trans h1
  rw [MonoidAlgebra.one_def, CyclicTwo.gen, MonoidAlgebra.single_left_inj one_ne_zero] at h2
  exact absurd h2 (by decide)

open QuantumGroup QuantumGroup.SemiRestricted in
/-- Example. The simple weight modules of quantum `sl(2)` at `q = exp (π i / r)` whose degree is not
integral form a trivalent-ambidextrous pair with the function `(-1) ^ (r - 1) r {α} / {r α}`, which
is not zero on them, while their quantum dimensions, the traces of `K ^ (1 - r)`, vanish. -/
theorem exists_isTrivalentAmbidextrous_weightModules (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    ∃ d : WeightRep r → ℂ,
      IsTrivalentAmbidextrous ℂ (RelativeModular.IsGenericSimple ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) d ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        d (WeightRep.typical r α) =
          (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) ∧
        d (WeightRep.typical r α) ≠ 0 ∧
        LinearMap.trace ℂ (WeightRep.typical r α).obj.V ((WeightRep.typical r α).obj.ρ
          (QuantumSlTwo.Kinv (UnrolledSl2.rootQ r) ^ (r - 1))) = 0 := by
  obtain ⟨d, hC, hd⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  refine ⟨d, hC.isTrivalentAmbidextrous, fun α hα => ⟨hd α hα, ?_,
    WeightRep.trace_Kinv_pow_typical hr α⟩⟩
  rw [hd α hα, ← CGP.ModifiedDim.eq_of_not_int (NeZero.ne r) hα]
  exact CGP.ModifiedDim.ne_zero (NeZero.ne r) (Or.inl hα)

section General

universe w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property. The law of the source: a class of simple objects that is closed under duals, with a
function that is invariant under duality and isomorphism, is a trivalent-ambidextrous pair exactly
when the cuts of every trivalent graph on the sphere with colours in the class give the same number
at all points that are joined in the graph. -/
theorem isTrivalentAmbidextrous_iff_cutValue_eq {A : ObjectProperty C} {d : C → k}
    (hA : ∀ V, A V → ModifiedTrace.IsSimple k V) (hA' : ∀ V, A V → A (Vᘁ : C))
    (hd : ∀ V, A V → d (Vᘁ : C) = d V) (hd' : ∀ V W, A V → A W → (V ≅ W) → d V = d W) :
    IsTrivalentAmbidextrous k A d ↔
      ∀ P P' : MarkedDrawing C, P.IsColouredBy A → IsTrivalent (P.lower ≫ P.upper) →
        Relation.EqvGen IsNextPoint P P' → P.cutValue k d = P'.cutValue k d :=
  isTrivalentAmbidextrous_iff.trans
    ⟨fun h => h.2.2.2.2, fun h => ⟨hA, hA', hd, hd', h⟩⟩

/-- Property. In a relative spherical category with simple objects in all degrees outside `X` and no
zero tensor products of them, the functions that form trivalent-ambidextrous pairs are the values at
the identities of the ambidextrous traces: the law for two vertices gives that for all endomorphisms
of `V ⊗ W`. -/
theorem isTrivalentAmbidextrous_iff_exists_isAmbidextrousTrace {G : Type w₁} [AddCommGroup G]
    {𝒞 : G → ObjectProperty C} {X : Set G} {d₀ d : C → k}
    (hC : RelativeModular.IsRelativeSpherical k 𝒞 X d₀)
    (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, RelativeModular.IsGenericSimple k 𝒞 X V →
      RelativeModular.IsGenericSimple k 𝒞 X W → ¬Limits.IsZero (V ⊗ W)) :
    IsTrivalentAmbidextrous k (RelativeModular.IsGenericSimple k 𝒞 X) d ↔
      ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
        IsAmbidextrousTrace k (RelativeModular.IsGenericSimple k 𝒞 X) t ∧
        ∀ V, RelativeModular.IsGenericSimple k 𝒞 X V → d V = t V (𝟙 V) ∧ d (Vᘁ : C) = d V := by
  refine ⟨fun h => ?_, fun ⟨t, ht, hd⟩ => (ht.isPairwiseAmbidextrous (fun V hV => hV.1)
    hC.isTrivalentAmbidextrous.rightDual_mem hd).isTrivalentAmbidextrous⟩
  have hp := FurtherTheorems.RelativeSpherical.isPairwiseAmbidextrous_of_isGrading hC.small hC.grading
    hC.isSemisimpleClass (fun _ => Iff.rfl) h hsimple htensor
  obtain ⟨t, ht, htd⟩ := hp.exists_isAmbidextrousTrace
  exact ⟨t, ht, fun V hV => ⟨(htd V hV).symm, hp.apply_dual hV⟩⟩

end General

end

end FurtherTheory.TrivalentAmbidextrousSanity
