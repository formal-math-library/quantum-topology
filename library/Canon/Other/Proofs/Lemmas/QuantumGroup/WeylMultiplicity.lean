import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleGlobal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weight multiplicities of Weyl modules

The basis of the Weyl module by global elements consists of weight vectors with the weights of the
basis of `V(λ)` at generic parameter given by the same elements. So at every parameter the Weyl
module has the weight multiplicities of `V(λ)`, and its highest weight has multiplicity one.

## Main statements

* `Canon.LusztigSpecialisation.finrank_weightSpace_weylModule`
* `Canon.LusztigSpecialisation.finrank_weightSpace_weylModule_top`
-/

noncomputable section

open Finsupp Module

namespace Canon

/-- A vector of a member of an independent family in the span of vectors of members is in the span
of those in its member. -/
lemma mem_span_of_mem_of_iSupIndep {R M J B : Type*} [Field R] [AddCommGroup M] [Module R M]
    {W : J → Submodule R M} (hW : iSupIndep W) {f : B → M} {wt : B → J} {s : Set B}
    (hf : ∀ x ∈ s, f x ∈ W (wt x)) {μ : J} {v : M} (hv : v ∈ W μ)
    (hs : v ∈ Submodule.span R (f '' s)) :
    v ∈ Submodule.span R (f '' {x ∈ s | wt x = μ}) := by
  have hle : Submodule.span R (f '' s) ≤
      Submodule.span R (f '' {x ∈ s | wt x = μ}) ⊔ ⨆ l ≠ μ, W l := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : wt x = μ
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, ⟨hx, h⟩, rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (hf x hx)))
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hle hs)
  have haW : a ∈ W μ := by
    refine (Submodule.span_le.2 ?_) ha
    rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact hf x hx
  rw [Submodule.disjoint_def.1 (hW μ) c (by simpa using sub_mem hv haW) hc, add_zero]
  exact ha

/-- When the vectors of a basis lie in members of an independent family of subspaces, a member has
the dimension of the number of basis vectors in it. -/
lemma finrank_eq_card_of_basis_mem {R M J B : Type*} [Field R] [AddCommGroup M] [Module R M]
    {W : J → Submodule R M} (hW : iSupIndep W) (b : Basis B R M) (wt : B → J)
    (hb : ∀ x, b x ∈ W (wt x)) (μ : J) : finrank R (W μ) = Nat.card {x // wt x = μ} := by
  have hspan : W μ = Submodule.span R (Set.range fun x : {x // wt x = μ} => b x.1) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · refine Submodule.span_mono ?_ (mem_span_of_mem_of_iSupIndep hW (f := b) (wt := wt)
        (s := Set.univ) (fun x _ => hb x) hv (by rw [Set.image_univ, b.span_eq]; trivial))
      rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro _ ⟨⟨x, rfl⟩, rfl⟩
      exact hb x
  rw [hspan]
  have hli : LinearIndependent R fun x : {x // wt x = μ} => b x.1 :=
    b.linearIndependent.comp _ Subtype.val_injective
  exact finrank_eq_nat_card_basis (Basis.span hli)

open QuantumGroup lusztigForm NegativeHalf

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

namespace lusztigForm

variable (n) in
/-- The weight of a global label below `λ`. -/
def labelWeight (b : GlobalLabel D) : I → ℤ :=
  (fun i => (n i : ℤ)) -
    D.weightLattice.rootHom (((crystalLabelling D).deg b).mapRange Nat.cast Nat.cast_zero)

/-- The degree of a word in the two gradings. -/
lemma fDegree_eq_mapRange (w : List (I × ℕ)) :
    fDegree w = (w.map fun p => single p.1 p.2).sum.mapRange Nat.cast Nat.cast_zero := by
  induction w with
  | nil => simp [fDegree]
  | cons p w ih =>
    rw [fDegree_cons, List.map_cons, List.sum_cons, mapRange_add Nat.cast_add, mapRange_single, ih]

/-- An integral element of degree `η` is a combination of products of divided powers of that
degree. -/
lemma exists_fMonomial_induction {x : NegativeHalf D} {η : I →₀ ℕ}
    (hx : x ∈ integralForm D) (hη : x ∈ NegativeHalf.weightSpace η)
    (P : lusztigForm D → Prop) (h0 : P 0) (hadd : ∀ y z, P y → P z → P (y + z))
    (hsmul : ∀ (c : LaurentPolynomial ℚ) y, P y → P (c • y))
    (hw : ∀ w, fDegree w = η.mapRange Nat.cast Nat.cast_zero → P (fMonomial D w)) :
    ∃ g : lusztigForm D, P g ∧
      (g : GenericQuantumGroup D) = toQuantumGroup D.rootLattice x := by
  have h := mem_span_dividedWord_image hx hη
  clear hx hη
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hwb, rfl⟩ := hy
    exact ⟨fMonomial D w, hw w (by
      rw [fDegree_eq_mapRange, show (w.map fun p => single p.1 p.2).sum = η from hwb]),
      coe_fMonomial w⟩
  | zero => exact ⟨0, h0, by simp⟩
  | add a c _ _ ha hc =>
    obtain ⟨g, hg, eg⟩ := ha
    obtain ⟨g', hg', eg'⟩ := hc
    exact ⟨g + g', hadd _ _ hg hg', by rw [AddMemClass.coe_add, eg, eg', map_add]⟩
  | smul c a _ ha =>
    obtain ⟨g, hg, eg⟩ := ha
    obtain ⟨p, hp⟩ := exists_rationalLaurentHom_eq c
    refine ⟨p • g, hsmul _ _ hg, ?_⟩
    rw [SetLike.val_smul, eg, QuantumGroup.laurent_smul_def, hp, Subring.smul_def, map_smul]

/-- The reversed global element of a label is a combination of products of divided powers of its
degree. -/
lemma globalMonomial_induction (b : GlobalLabel D) :
    ∀ P : lusztigForm D → Prop, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ (c : LaurentPolynomial ℚ) x, P x → P (c • x)) →
      (∀ w, (∀ n, fWeight D n w = labelWeight n b) → P (fMonomial D w)) →
      P (globalMonomial b) := by
  intro P h0 hadd hsmul hw
  have hg := (crystalLabelling D).isGlobal_globalVec (crystalLabelling_isCompatible D) b
  obtain ⟨g, hP, e⟩ := exists_fMonomial_induction (rev_mem_integralForm hg.mem_integralForm)
    (rev_mem_weightSpace hg.mem_weightSpace) P h0 hadd hsmul fun w hw' => hw w fun n => by
      rw [fWeight, hw']
      rfl
  rwa [show globalMonomial b = g from Subtype.ext ((coe_globalMonomial b).trans e.symm)]

/-- The image of a global label in `V(λ)` has the weight of the label. -/
lemma projHighestWeight_mem_weightSpace (b : GlobalLabel D) :
    projHighestWeight D n (revGlobal b) ∈
      QuantumGroup.weightSpace D qVar (HighestWeightModule D n) (labelWeight n b) := by
  rw [← globalMonomial_smul_highestWeightVector]
  refine globalMonomial_induction b (fun g => (g : GenericQuantumGroup D) •
    highestWeightVector D n ∈ QuantumGroup.weightSpace D qVar _ (labelWeight n b)) (by simp)
    (fun x y hx hy => by rw [AddMemClass.coe_add, add_smul]; exact add_mem hx hy)
    (fun c x hx => by
      rw [SetLike.val_smul, QuantumGroup.laurent_smul_def, smul_assoc]
      exact Submodule.smul_mem _ _ hx)
    fun w hw => QuantumGroup.mem_weightSpace.2 fun i => ?_
  rw [← hw n]
  exact Ki_smul_fVector i w

/-- The images of the labels with `ε_i ≤ λ_i` span `V(λ)`. -/
lemma span_projHighestWeight_weylLabels :
    Submodule.span (RatFunc ℚ) (Set.range fun b : LusztigSpecialisation.weylLabels D n =>
      projHighestWeight D n (revGlobal b.1)) = ⊤ := by
  set S := Submodule.span (RatFunc ℚ) (Set.range fun b : LusztigSpecialisation.weylLabels D n =>
      projHighestWeight D n (revGlobal b.1))
  have hF : ∀ w, fVector D n w ∈ S := fun w => by
    suffices key : ∀ g ∈ Submodule.span (LaurentPolynomial ℚ) (Set.range (globalMonomial (D := D))),
        (g : GenericQuantumGroup D) • highestWeightVector D n ∈ S from
      key _ (mem_span_globalMonomial (show fMonomial D w ∈ negativePart D from
        Submodule.subset_span ⟨w, rfl⟩))
    intro g hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [globalMonomial_smul_highestWeightVector]
      by_cases hb : b ∈ LusztigSpecialisation.weylLabels D n
      · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
      · unfold revGlobal
        rw [(crystalLabelling D).projHighestWeight_rev_globalVec
          (crystalLabelling_isCompatible D) hb]
        exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [AddMemClass.coe_add, add_smul]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [SetLike.val_smul, QuantumGroup.laurent_smul_def, smul_assoc]
      exact Submodule.smul_mem _ _ ha
  have hform : ∀ y ∈ formSpan D n, y ∈ S := fun y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact S.smul_mem _ (hF _)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | neg a _ ha => exact neg_mem ha
  suffices key : ∀ (u : GenericQuantumGroup D), ∀ w, u • fVector D n w ∈ S by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (highestWeightIdeal D n) x
    change HighestWeightModule.mk D n u ∈ S
    rw [HighestWeightModule.mk_eq_smul]
    simpa using key u []
  have hgen : ∀ (g : lusztigForm D) w, (g : GenericQuantumGroup D) • fVector D n w ∈ S :=
    fun g w => hform _ (coe_smul_mem g (fVector_mem w))
  intro u
  have hu : u ∈ Algebra.adjoin (RatFunc ℚ)
      (Set.range (QuantumGroup.E (R := D.rootLattice) (q := qVar)) ∪ Set.range QuantumGroup.F ∪
        Set.range QuantumGroup.K) := by
    rw [adjoin_generators]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
    · intro w
      simpa [lusztigForm.dividedE, QuantumGroup.dividedE, qFactorial_succ, qFactorial_zero,
        qNat_one] using hgen (lusztigForm.dividedE D i 1) w
    · intro w
      simpa [lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial_succ, qFactorial_zero,
        qNat_one] using hgen (lusztigForm.dividedF D i 1) w
    · exact hgen (lusztigForm.K D γ)
  | algebraMap c => intro w; rw [algebraMap_smul]; exact S.smul_mem _ (hF w)
  | add a b _ _ ha hb => intro w; rw [add_smul]; exact add_mem (ha w) (hb w)
  | mul a b _ _ ha hb =>
    intro w
    rw [mul_smul]
    suffices key : ∀ y ∈ S, a • y ∈ S from key _ (hb w)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      simp only [← globalMonomial_smul_highestWeightVector]
      suffices key : ∀ g ∈ negativePart D,
          a • (g : GenericQuantumGroup D) • highestWeightVector D n ∈ S from
        key _ (globalMonomial_mem b.1)
      intro g hmem
      induction hmem using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact ha w
      | zero => simp
      | add p q _ _ hp hq => rw [AddMemClass.coe_add, add_smul, smul_add]; exact add_mem hp hq
      | smul c p _ hp =>
        rw [SetLike.val_smul, QuantumGroup.laurent_smul_def, smul_assoc, smul_comm]
        exact S.smul_mem _ hp
    | zero => simp
    | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
    | smul c p _ hp => rw [smul_comm]; exact S.smul_mem _ hp

/-- A word of degree zero is one. -/
lemma fMonomial_eq_one_of_fDegree_eq_zero : ∀ w : List (I × ℕ), fDegree w = 0 →
    fMonomial D w = 1
  | [], _ => rfl
  | p :: w, h => by
    rw [fDegree_cons, add_eq_zero_iff_of_nonneg (single_nonneg.2 (Int.natCast_nonneg _))
      (fDegree_nonneg w), single_eq_zero] at h
    rw [show fMonomial D (p :: w) = lusztigForm.dividedF D p.1 p.2 * fMonomial D w from rfl,
      fMonomial_eq_one_of_fDegree_eq_zero w h.2, mul_one, show p.2 = 0 by exact_mod_cast h.1,
      dividedF_zero]

end lusztigForm

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- A vector of the basis by global elements has the weight of its label. -/
lemma weylGlobalVector_mem_weightSpace (b : GlobalLabel D) :
    weylGlobalVector D ζ n b ∈ weightSpace D ζ (WeylModule D ζ n) (labelWeight n b) :=
  globalMonomial_induction b (fun g => ofForm D ζ g • weylVector D ζ n ∈
      weightSpace D ζ (WeylModule D ζ n) (labelWeight n b)) (by simp)
    (fun x y hx hy => by rw [map_add, add_smul]; exact add_mem hx hy)
    (fun c x hx => by rw [ofForm_smul, smul_assoc]; exact Submodule.smul_mem _ _ hx)
    fun w hw => hw n ▸ fMonomial_smul_weylVector_mem_weightSpace D ζ n w

/-- At every parameter the Weyl module has the weight multiplicities of `V(λ)`. -/
theorem finrank_weightSpace_weylModule (μ : I → ℤ) :
    finrank k (weightSpace D ζ (WeylModule D ζ n) μ) =
      finrank (RatFunc ℚ) (QuantumGroup.weightSpace D qVar (HighestWeightModule D n) μ) := by
  have hli : LinearIndependent (RatFunc ℚ) fun b : weylLabels D n =>
      projHighestWeight D n (revGlobal b.1) :=
    (crystalLabelling D).linearIndependent_proj_rev_globalVec (crystalLabelling_isCompatible D) n
  rw [finrank_eq_card_of_basis_mem iSupIndep_weightSpace (weylGlobalBasis D ζ n)
      (fun b => labelWeight n b.1)
      (fun b => by rw [weylGlobalBasis_apply]; exact weylGlobalVector_mem_weightSpace ζ b.1),
    finrank_eq_card_of_basis_mem (QuantumGroup.iSupIndep_weightSpace fun _ hm h =>
        (Int.natCast_ne_zero.2 hm.ne') (qVar_zpow_injective
          (((zpow_natCast qVar _).trans h).trans (zpow_zero qVar).symm)))
      (Basis.mk hli span_projHighestWeight_weylLabels.ge)
      (fun b => labelWeight n b.1)
      (fun b => by rw [Basis.mk_apply]; exact projHighestWeight_mem_weightSpace b.1)]

/-- The highest weight of a Weyl module has multiplicity one, with the highest weight vector
spanning its weight space. -/
theorem weightSpace_weylModule_top (hD : D.IsFiniteType) :
    weightSpace D ζ (WeylModule D ζ n) (fun i => (n i : ℤ)) = k ∙ weylVector D ζ n := by
  refine le_antisymm (fun x hx => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 weylVector_mem_weightSpace)
  have hx' : x ∈ (k ∙ weylVector D ζ n) ⊔
      ⨆ (μ) (_ : μ ≠ fun i => (n i : ℤ)), weightSpace D ζ (WeylModule D ζ n) μ := by
    refine Submodule.span_le.2 ?_
      (span_fMonomial_smul_weylVector.ge (Submodule.mem_top (x := x)))
    rintro _ ⟨w, rfl⟩
    by_cases hw : fWeight D n w = fun i => (n i : ℤ)
    · have hw' : fMonomial D w = 1 := by
        have h0 : fDegree w = 0 := by
          refine hD.rootHom_injective ?_
          rw [map_zero]
          exact sub_eq_self.1 hw
        refine fMonomial_eq_one_of_fDegree_eq_zero w h0
      simp only [hw', map_one, one_smul]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hw
        (fMonomial_smul_weylVector_mem_weightSpace D ζ n w)))
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
  have haW := (Submodule.span_singleton_le_iff_mem _ _).2
    (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n)) ha
  rw [Submodule.disjoint_def.1 (iSupIndep_weightSpace (D := D) (ζ := ζ)
    (V := WeylModule D ζ n) _) c (by simpa using sub_mem hx haW) hc, add_zero]
  exact ha

/-- The multiplicity of the highest weight of a Weyl module is one. -/
theorem finrank_weightSpace_weylModule_top (hD : D.IsFiniteType) :
    finrank k (weightSpace D ζ (WeylModule D ζ n) fun i => (n i : ℤ)) = 1 := by
  rw [weightSpace_weylModule_top ζ hD, finrank_span_singleton (weylVector_ne_zero D ζ n)]

end LusztigSpecialisation

end Canon
