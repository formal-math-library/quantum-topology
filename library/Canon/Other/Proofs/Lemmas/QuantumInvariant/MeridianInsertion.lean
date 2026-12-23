import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletEncircle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.InvertibleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WordMeridian

/-!
# Meridians of the two-dimensional module that keep a closed word from vanishing

For a closed word on typical strands with parameters whose final sums lie outside the integers,
polynomials in meridians coloured by the two-dimensional module project the line onto its summand
of top weight, where the word is a non-zero scalar. So with suitable meridians among the strands,
which the deletion of those strands erases, the modified trace of the word is not zero.

## Main definitions

* `Canon.SlicedTangle.padColours`: further first strands of one colour.
* `Canon.SlicedTangle.padHom`: a morphism of a line beside further first strands.
* `Canon.UnrolledWeightModule.lineParameter`: the parameter of the summand of top weight.

## Main results

* `Canon.UnrolledWeightModule.exists_insertion_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace SlicedTangle

open BraidWord

universe v u

/-- `k` further first strands of one colour. -/
def padColours {α : Type*} (x : α) {n : ℕ} : ∀ k, (Fin (n + 1) → α) → Fin (n + k + 1) → α
  | 0, c => c
  | k + 1, c => Fin.cons x (padColours x k c)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism of a line beside further first strands. -/
def padHom (x : C) {n : ℕ} {c : Fin (n + 1) → C} (g : lineObj c ⟶ lineObj c) :
    ∀ k, lineObj (padColours x k c) ⟶ lineObj (padColours x k c)
  | 0 => g
  | k + 1 => x ◁ padHom x g k

theorem padHom_comp (x : C) {n : ℕ} {c : Fin (n + 1) → C} (g h : lineObj c ⟶ lineObj c) :
    ∀ k, padHom x (g ≫ h) k = padHom x g k ≫ padHom x h k
  | 0 => rfl
  | k + 1 => (congrArg (x ◁ ·) (padHom_comp x g h k)).trans (whiskerLeft_comp x _ _)

variable [BraidedCategory C] [RibbonCategory C]

theorem IsMeridian.padHom {x : C} {n : ℕ} {c : Fin (n + 1) → C} {g : lineObj c ⟶ lineObj c}
    (hg : IsMeridian x c g) : ∀ k, IsMeridian x (padColours x k c) (SlicedTangle.padHom x g k)
  | 0 => hg
  | k + 1 => (IsMeridian.padHom hg k).cons x

/-- A word acts invertibly. -/
theorem WordActs.isIso {n : ℕ} : ∀ {w : BraidWord (n + 1)} {c d : Fin (n + 1) → C}
    {f : lineObj c ⟶ lineObj d}, WordActs c d w f → IsIso f := by
  intro w c d f hf
  obtain ⟨p, rfl⟩ := hf
  have : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → C) (t : List (TangleEnd C))
      (h : IsPath (upEnds c) (wordSlices (Coupon := CouponColour C) c w) t),
      IsIso (evalPath (_root_.id : C → C) RenormalizedInvariant.couponColour _ h) := by
    intro w
    induction w with
    | nil =>
      intro c t h
      show IsIso (eqToHom _)
      infer_instance
    | cons l w ih =>
      intro c t h
      have ht := tgt_letterSlice (Coupon := CouponColour C) c l
      have hw : IsPath (upEnds (coloursAbove c l.1))
          (wordSlices (Coupon := CouponColour C) (coloursAbove c l.1) w) t := ht ▸ h.2
      rw [show evalPath (_root_.id : C → C) RenormalizedInvariant.couponColour _ h = _ from
        ADO.evalPath_cons (_root_.id : C → C) RenormalizedInvariant.couponColour
          (letterSlice c l) h ht hw]
      have := ih _ _ hw
      refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ this
      have he : IsIso (Generator.eval (_root_.id : C → C) RenormalizedInvariant.couponColour
          (letterSlice (Coupon := CouponColour C) c l).gen) := by
        obtain ⟨p, _ | _⟩ := l
        · exact Iso.isIso_hom (whiskerLeftIso _ (ρ_ _) ≪≫ (β_ _ _).symm ≪≫
            whiskerLeftIso _ (ρ_ _).symm)
        · exact Iso.isIso_hom (whiskerLeftIso _ (ρ_ _) ≪≫ β_ _ _ ≪≫
            whiskerLeftIso _ (ρ_ _).symm)
      have hp := isIso_padEnds (_root_.id : C → C) (letterSlice (Coupon := CouponColour C) c l).left
        (letterSlice (Coupon := CouponColour C) c l).right
        (Generator.eval (_root_.id : C → C) RenormalizedInvariant.couponColour
          (letterSlice (Coupon := CouponColour C) c l).gen)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ hp
        inferInstance)
  exact this w c _ p

/-- **Meridians insert as strands that the deletion erases.** -/
theorem exists_insertion {k₀ : Type*} [CommRing k₀] [Preadditive C] [Linear k₀ C]
    {I : ObjectProperty C} {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k₀] k₀)} (hI : IsObjectIdeal I)
    (ht : IsModifiedTrace k₀ I t) (x : C) {n : ℕ} {c : Fin (n + 1) → C}
    (hc : I (lineObj c)) {w : BraidWord (n + 1)} {f : lineObj c ⟶ lineObj c}
    (hf : WordActs c c w f) :
    ∀ gs : List (End (lineObj c)), (∀ g ∈ gs, IsMeridian x c g) →
      ∃ (k : ℕ) (v : BraidWord (n + k + 1))
        (F : lineObj (padColours x k c) ⟶ lineObj (padColours x k c))
        (hk : I (lineObj (padColours x k c))),
        WordActs (padColours x k c) (padColours x k c) v F ∧
        (∀ {α : Type} (y : α) (d : Fin (n + 1) → α),
          topColours (padColours y k d) v = padColours y k (topColours d w)) ∧
        (∀ s : Fin (n + 1) → ℕ, blockLetters v (padColours 0 k s) = blockLetters w s) ∧
        ∀ g₀ : lineObj c ⟶ lineObj c,
          t _ hk (padHom x g₀ k ≫ F) = t _ hc (g₀ ≫ (gs.reverse.prod : End (lineObj c)) ≫ f)
  | [], _ => ⟨0, w, f, hc, hf, fun _ _ => rfl, fun _ => rfl, fun g₀ => by
      rw [List.reverse_nil, List.prod_nil]
      exact congrArg (t _ hc) (congrArg (g₀ ≫ ·) (Category.id_comp f).symm)⟩
  | g :: gs, hgs => by
    obtain ⟨k, v, F, hk, hF, htop, hblock, htr⟩ :=
      exists_insertion hI ht x hc hf gs fun g' h => hgs g' (List.mem_cons_of_mem _ h)
    obtain ⟨u, h, hu, hlt, hpure, hpure', hu0⟩ :=
      (hgs g List.mem_cons_self).padHom k
    have hk' : I (x ⊗ lineObj (padColours x k c)) := hI.tensor_left x hk
    refine ⟨k + 1, (u ++ BraidWord.shiftUp v : BraidWord (n + k + 1 + 1)), h ≫ x ◁ F, hk',
      WordActs.comp (hpure' _) hu (hF.shiftUp x), fun y d => ?_, fun s => ?_, fun g₀ => ?_⟩
    · show topColours (Fin.cons y (padColours y k d)) (u ++ BraidWord.shiftUp v :
        BraidWord (n + k + 1 + 1)) = Fin.cons y (padColours y k (topColours d w))
      rw [topColours_append', hpure, topColours_shiftUp, htop]
    · show blockLetters (u ++ BraidWord.shiftUp v : BraidWord (n + k + 1 + 1))
        (Fin.cons 0 (padColours 0 k s)) = _
      rw [blockLetters_append_topColours, hpure, hu0, blockLetters_shiftUp, hblock,
        List.nil_append]
      exact (List.map_congr_left fun p _ => by cases p; simp).trans (List.map_id _)
    · show t (x ⊗ lineObj (padColours x k c)) hk' (x ◁ padHom x g₀ k ≫ h ≫ x ◁ F) = _
      rw [ht.left_partial hk hk', leftPartialTrace_naturality, hlt, ← Category.assoc,
        ← padHom_comp, htr, List.reverse_cons, List.prod_append, List.prod_singleton,
        End.mul_def]
      simp only [Category.assoc]

end SlicedTangle

namespace UnrolledWeightModule

open SlicedTangle UnrolledQuantumGroup ModifiedTraceConstruction
open scoped TensorProduct

variable {r : ℕ} [r.AtLeastTwo]

/-- Whiskering on the left, on endomorphisms, as a map of algebras. -/
def whiskerEnd (V S : UnrolledWeightModule r) : End S →ₐ[ℂ] End (V ⊗ S) :=
  AlgHom.ofLinearMap
    { toFun := fun g => V ◁ g
      map_add' := fun g h => MonoidalPreadditive.whiskerLeft_add g h
      map_smul' := fun c g => MonoidalLinear.whiskerLeft_smul V c g }
    (whiskerLeft_id V S) fun g h => whiskerLeft_comp V h g

/-- The parameter of the summand of top weight of a line. -/
def lineParameter (r : ℕ) {m : ℕ} (a : Fin (m + 1) → ℂ) : ℂ :=
  ∑ i, a i + m * ((r : ℂ) - 1)

/-- One more typical factor on the left of a module projected onto a summand of top weight. -/
theorem exists_top_retract_cons (a L : ℂ) (h : ∀ n : ℤ, a + L ≠ n) {S : UnrolledWeightModule r}
    {N : ℕ} {x : S.obj} (htop : HasTopLine S (L + r - 1) N x)
    {ι : highestWeightModule r L ⟶ S} {ψ : S ⟶ highestWeightModule r L} (hιψ : ι ≫ ψ = 𝟙 _) :
    ∃ (x' : (highestWeightModule r a ⊗ S).obj)
      (ι' : highestWeightModule r (a + L + (r - 1)) ⟶ highestWeightModule r a ⊗ S)
      (ψ' : highestWeightModule r a ⊗ S ⟶ highestWeightModule r (a + L + (r - 1))),
      HasTopLine (highestWeightModule r a ⊗ S) (a + L + (r - 1) + r - 1) (r - 1 + N) x' ∧
      ι' ≫ ψ' = 𝟙 _ ∧ ∃ P : Polynomial ℂ, ψ' ≫ ι' = highestWeightModule r a ◁ (ψ ≫ ι) ≫
        (Polynomial.aeval (R := ℂ) (A := End (highestWeightModule r a ⊗ S))
          (encircle (doublet r) (highestWeightModule r a ⊗ S)) P :
            highestWeightModule r a ⊗ S ⟶ highestWeightModule r a ⊗ S) := by
  obtain ⟨j, φ, hjφ, P, hP⟩ := exists_top_retract (r := r) a L h
  refine ⟨(Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] x,
    j ≫ highestWeightModule r a ◁ ι, highestWeightModule r a ◁ ψ ≫ φ, ?_, ?_, P, ?_⟩
  · have := (hasTopLine_highestWeightModule (r := r) a).tensor htop
    rwa [show a + r - 1 + (L + r - 1) = a + L + ((r : ℂ) - 1) + r - 1 by ring] at this
  · rw [Category.assoc, ← whiskerLeft_comp_assoc, hιψ, whiskerLeft_id, Category.id_comp, hjφ]
  · rw [whiskerLeft_comp, Category.assoc, Category.assoc,
      aeval_encircle_natural (doublet r) (highestWeightModule r a ◁ ι) P,
      ← Category.assoc φ, hP]

/-- Endomorphisms got from meridians by linear combinations and composites. -/
abbrev meridianAlgebra {m : ℕ} (c : Fin m → UnrolledWeightModule r) :
    Subalgebra ℂ (End (lineObj c)) :=
  Algebra.adjoin ℂ {g : End (lineObj c) | IsMeridian (doublet r) c g}

/-- A strand on the left keeps the algebra of meridians. -/
theorem whiskerLeft_mem_meridianAlgebra {m : ℕ} (V : UnrolledWeightModule r)
    {c : Fin m → UnrolledWeightModule r} {g : End (lineObj c)} (hg : g ∈ meridianAlgebra c) :
    whiskerEnd V (lineObj c) g ∈ Algebra.adjoin ℂ {g : End (V ⊗ lineObj c) |
      IsMeridian (doublet r) (Fin.cons V c : Fin (m + 1) → UnrolledWeightModule r) g} := by
  have h : whiskerEnd V (lineObj c) g ∈
      (meridianAlgebra c).map (whiskerEnd V (lineObj c)) := Subalgebra.mem_map.2 ⟨_, hg, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono (R := ℂ) ?_ h
  rintro _ ⟨g', hg', rfl⟩
  exact hg'.cons V

/-- **Polynomials in meridians project a line onto its summand of top weight.** -/
theorem exists_top_projection : ∀ {m : ℕ} (a : Fin (m + 1) → ℂ)
    (_ : ∀ i, ∀ n : ℤ, ∑ j ∈ Finset.Ici i, a j ≠ n)
    (c : Fin (m + 1) → UnrolledWeightModule r) (_ : c = highestWeightModule r ∘ a),
    ∃ (N : ℕ) (x : (lineObj c).obj)
      (ι : highestWeightModule r (lineParameter r a) ⟶ lineObj c)
      (ψ : lineObj c ⟶ highestWeightModule r (lineParameter r a)),
      HasTopLine (lineObj c) (lineParameter r a + r - 1) N x ∧
      ι ≫ ψ = 𝟙 _ ∧
      @Membership.mem (End (lineObj c)) _ _ (meridianAlgebra c) (ψ ≫ ι)
  | 0, a, _, _, rfl => by
    have e : lineParameter r a = a 0 := by simp [lineParameter]
    rw [e]
    have h := (hasTopLine_highestWeightModule (r := r) (a 0)).tensor HasTopLine.unit
    rw [add_zero, add_zero] at h
    refine ⟨_, _, (ρ_ (highestWeightModule r (a 0))).inv,
      (ρ_ (highestWeightModule r (a 0))).hom, h, Iso.inv_hom_id _, ?_⟩
    exact Eq.subst (motive := fun z => z ∈ meridianAlgebra (highestWeightModule r ∘ a))
      (ρ_ (highestWeightModule r (a 0))).hom_inv_id.symm (one_mem _)
  | m + 1, a, ha, c, hc => by
    obtain ⟨N, x, ι, ψ, htop, hιψ, hmem⟩ := exists_top_projection (Fin.tail a) (fun i n => by
      have := ha i.succ n
      rwa [← Fin.map_succEmb_Ici, Finset.sum_map] at this) (Fin.tail c)
      (funext fun i => congrFun hc i.succ)
    obtain ⟨c₀, c', rfl⟩ : ∃ b, ∃ d : Fin (m + 1) → UnrolledWeightModule r, c = Fin.cons b d :=
      ⟨_, _, (Fin.cons_self_tail c).symm⟩
    obtain rfl : c₀ = highestWeightModule r (a 0) := congrFun hc 0
    have e : a 0 + lineParameter r (Fin.tail a) + ((r : ℂ) - 1) = lineParameter r a := by
      simp only [lineParameter, Fin.sum_univ_succ, Fin.tail]
      push_cast; ring
    have hL : ∀ n : ℤ, a 0 + lineParameter r (Fin.tail a) ≠ n := fun n hn => ha 0
      (n - m * ((r : ℤ) - 1)) (by
        rw [show Finset.Ici (0 : Fin (m + 1 + 1)) = Finset.univ by ext; simp, Fin.sum_univ_succ]
        simp only [lineParameter, Fin.tail] at hn
        push_cast
        linear_combination hn)
    obtain ⟨x', ι', ψ', htop', hid, P, hP⟩ := exists_top_retract_cons _ _ hL htop hιψ
    rw [← e]
    refine ⟨_, x', ι', ψ', htop', hid, ?_⟩
    let W := highestWeightModule r (a 0) ⊗ lineObj c'
    let A : Subalgebra ℂ (End W) := Algebra.adjoin ℂ {g : End W | IsMeridian (doublet r)
      (Fin.cons (highestWeightModule r (a 0)) c' : Fin (m + 1 + 1) → UnrolledWeightModule r) g}
    have hE : (encircle (doublet r) W : End W) ∈ A := Algebra.subset_adjoin
      (IsMeridian.encircle (doublet r)
        (Fin.cons (highestWeightModule r (a 0)) c' : Fin (m + 1 + 1) → UnrolledWeightModule r))
    have h1 : Polynomial.aeval (R := ℂ) (A := End W) (encircle (doublet r) W) P ∈ A :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hE) (Polynomial.aeval_mem_adjoin_singleton ℂ _)
    have h2 : whiskerEnd (highestWeightModule r (a 0)) (lineObj c') (ψ ≫ ι) ∈ A :=
      whiskerLeft_mem_meridianAlgebra (highestWeightModule r (a 0)) hmem
    have h3 := Subalgebra.mul_mem A h1 h2
    exact (Eq.subst (motive := fun z : W ⟶ W => @Membership.mem (End W) _ _ A z) hP.symm h3 :)

/-- A word on typical strands acts on the summand of top weight by a scalar that is not zero. -/
theorem exists_comp_eq_smul {S : UnrolledWeightModule r} {L : ℂ} {N : ℕ} {x : S.obj}
    (htop : HasTopLine S (L + r - 1) N x) {ι : highestWeightModule r L ⟶ S}
    {ψ : S ⟶ highestWeightModule r L} (hιψ : ι ≫ ψ = 𝟙 _) {f : S ⟶ S} (hf : IsIso f) :
    ∃ c : ℂ, c ≠ 0 ∧ ι ≫ f = c • ι := by
  have hι : ι ≠ 0 := fun h => by
    rw [h, Limits.zero_comp] at hιψ
    have := hasScalarEnd_highestWeightModule (r := r) L
    exact one_ne_zero (α := ℂ) (HasScalarEnd_o.bijective_smul_id.1
      (show (fun z : ℂ => z • 𝟙 (highestWeightModule r L)) 1 =
        (fun z : ℂ => z • 𝟙 (highestWeightModule r L)) 0 from by simp [← hιψ]))
  obtain ⟨c, hc⟩ := htop.exists_hom_eq_smul (ι ≫ f) hι
  refine ⟨c, fun h0 => hι ?_, hc⟩
  rw [h0, zero_smul] at hc
  exact (cancel_mono f).1 (hc.trans Limits.zero_comp.symm)

/-- **Some meridians keep the modified trace of a closed word from vanishing.** -/
theorem exists_insertion_ne_zero {n : ℕ} (a : Fin (n + 1) → ℂ)
    (ha : ∀ i, ∀ z : ℤ, ∑ j ∈ Finset.Ici i, a j ≠ z) {w : BraidWord (n + 1)}
    {f : lineObj (highestWeightModule r ∘ a) ⟶ lineObj (highestWeightModule r ∘ a)}
    (hf : WordActs (highestWeightModule r ∘ a) (highestWeightModule r ∘ a) w f) :
    ∃ (k : ℕ) (v : BraidWord (n + k + 1))
      (F : lineObj (padColours (doublet r) k (highestWeightModule r ∘ a)) ⟶
        lineObj (padColours (doublet r) k (highestWeightModule r ∘ a)))
      (hk : rightIdealGeneratedBy (idealGenerator r)
        (lineObj (padColours (doublet r) k (highestWeightModule r ∘ a)))),
      WordActs (padColours (doublet r) k (highestWeightModule r ∘ a))
          (padColours (doublet r) k (highestWeightModule r ∘ a)) v F ∧
        (∀ {α : Type} (y : α) (d : Fin (n + 1) → α),
          BraidWord.topColours (padColours y k d) v =
            padColours y k (BraidWord.topColours d w)) ∧
        (∀ s : Fin (n + 1) → ℕ, BraidWord.blockLetters v (padColours 0 k s) =
          BraidWord.blockLetters w s) ∧
        typicalTrace r _ hk F ≠ 0 := by
  obtain ⟨N, x, ι, ψ, htop, hιψ, hmem⟩ := exists_top_projection (r := r) a ha _ rfl
  have hI : IsObjectIdeal (rightIdealGeneratedBy (idealGenerator r)) :=
    isObjectIdeal_rightIdealGeneratedBy _
  have ht := isModifiedTrace_typicalTrace (r := r)
  have hLn : ∀ z : ℤ, lineParameter r a ≠ z := fun z hz => ha 0 (z - n * ((r : ℤ) - 1)) (by
    rw [show Finset.Ici (0 : Fin (n + 1)) = Finset.univ by ext; simp]
    push_cast
    rw [← hz, lineParameter]
    ring)
  have hL := generated_highestWeightModule (r := r) (Or.inl hLn)
  have hc : rightIdealGeneratedBy (idealGenerator r) (lineObj (highestWeightModule r ∘ a)) :=
    hI.endsObject_mem ⟨(highestWeightModule r (a (Fin.last n)), true),
      by rw [BraidWord.upEnds_eq_ofFn, List.mem_ofFn]; exact ⟨_, rfl⟩,
      generated_highestWeightModule (r := r) (Or.inl fun z hz => ha (Fin.last n) z (by
        rw [show Finset.Ici (Fin.last n) = {Fin.last n} by ext; simp, Finset.sum_singleton, hz]))⟩
  obtain ⟨c, hc0, hfc⟩ := exists_comp_eq_smul htop hιψ hf.isIso
  have hproj : typicalTrace r _ hc ((ψ ≫ ι) ≫ f) ≠ 0 := by
    rw [Category.assoc, hfc, Linear.comp_smul, map_smul, ht.cyclic hc hL ψ ι, hιψ,
      typicalTrace_highestWeightModule (Or.inl hLn) hL]
    exact mul_ne_zero hc0 (modifiedDim_ne_zero (Or.inl hLn))
  obtain ⟨gs, hgs, hne⟩ : ∃ gs : List (End (lineObj (highestWeightModule r ∘ a))),
      (∀ g ∈ gs, IsMeridian (doublet r) (highestWeightModule r ∘ a) g) ∧
        typicalTrace r _ hc ((gs.prod : End (lineObj (highestWeightModule r ∘ a))) ≫ f) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hproj ?_
    let φ : End (lineObj (highestWeightModule r ∘ a)) →ₗ[ℂ] ℂ :=
      typicalTrace r _ hc ∘ₗ
        Linear.rightComp ℂ (lineObj (highestWeightModule r ∘ a)) f
    suffices h : ∀ g ∈ meridianAlgebra (highestWeightModule r ∘ a), φ g = 0 from h _ hmem
    intro g hg
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hg
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ hg
    intro g' hg'
    obtain ⟨gs, hgs, rfl⟩ := Submonoid.exists_list_of_mem_closure hg'
    exact hall gs hgs
  obtain ⟨k, v, F, hk, hF, htopc, hblock, htr⟩ :=
    exists_insertion hI ht (doublet r) hc hf gs.reverse fun g h => hgs g (List.mem_reverse.1 h)
  refine ⟨k, v, F, hk, hF, htopc, hblock, ?_⟩
  have h := htr (𝟙 _)
  rw [List.reverse_reverse, Category.id_comp] at h
  have hid : ∀ k, padHom (doublet r) (𝟙 (lineObj (highestWeightModule r ∘ a))) k = 𝟙 _ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (_ ◁ ·) ih).trans (whiskerLeft_id _ _)
  rw [hid, Category.id_comp] at h
  rw [h]
  exact hne

end UnrolledWeightModule

end Canon

end
