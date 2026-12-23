import Canon.Topology.Category.CompactlyGenerated.PointedSmash

/-!
# Based k-spaces are symmetric monoidal under the smash product

The associator, unitors and braiding send `[[a, b], c]` to `[a, [b, c]]`, `[1, a]` and `[a, 1]`
to `a`, and `[a, b]` to `[b, a]`.  They are continuous because the k-product preserves quotient
maps in each variable.

## Main definitions

* `KTopStar.instMonoidal`, `KTopStar.instBraided`, `KTopStar.instSymmetric`: the structure, to
  be switched on as local instances.
-/

universe u

open CategoryTheory MonoidalCategory KTop Topology OnePoint

namespace KTopStar

/-- The k-product `- × A` preserves quotient maps: a map out of `(Y/r) × A` is continuous once
its composite with `Y × A → (Y/r) × A` is. -/
theorem tensorQuotLeft (Y A Z : KTop.{u}) (r : Y → Y → Prop)
    (f : Pr (GeneratedByTopCat.of (Quot r)) A → Z)
    (hf : Continuous (fun x : Pr Y A ↦ f (ofP (Quot.mk r (fromP x).1) (fromP x).2))) :
    Continuous f := by
  have hsw : Continuous fun x : Pr A (GeneratedByTopCat.of (Quot r)) ↦
      f (ofP (fromP x).2 (fromP x).1) :=
    tensorQuot A Y Z r _ (hf.comp (plift (psnd A Y) (pfst A Y)).hom.hom.continuous)
  exact hsw.comp (plift (psnd _ _) (pfst _ _)).hom.hom.continuous

/-- A point of `S⁰` is the basepoint `∞` or the other point `1`. -/
theorem s0_cases (s : S0.{u}.right) : s = base S0 ∨ s = s0one := by
  obtain ⟨p, rfl⟩ : ∃ p : OnePoint PUnit.{u + 1}, toK p = s := ⟨fromK s, rfl⟩
  cases p with
  | infty => exact Or.inl rfl
  | coe x => exact Or.inr rfl

/-- The point of `OnePoint ∗` underlying a point of `S⁰`, as a continuous function. -/
theorem continuous_fromK_s0 :
    Continuous (fromK (T := OnePoint PUnit.{u + 1}) : S0.{u}.right → OnePoint PUnit.{u + 1}) :=
  WithGeneratedByTopology.continuous_equiv

/-- `λ` is continuous: `S⁰` is discrete, so it is continuous on each slice. -/
theorem lunitFun_continuous (A : Obj.{u}) : Continuous (lunitFun A) := by
  have hg : Continuous fun p : OnePoint PUnit.{u + 1} × A.right ↦
      p.1.elim (base A) fun _ ↦ p.2 := by
    refine continuous_prod_of_discrete_left.2 fun s ↦ ?_
    cases s with
    | infty => exact continuous_const
    | coe x => exact continuous_id
  have hp : Continuous fun z : Pr S0.right A.right ↦
      (fromK (T := OnePoint PUnit.{u + 1}) (fromP z).1, (fromP z).2) :=
    (continuous_fromK_s0.comp (pfst S0.right A.right).hom.hom.continuous).prodMk
      (psnd S0.right A.right).hom.hom.continuous
  exact continuous_quot_lift _ (hg.comp hp)

/-- `ρ` is continuous: `S⁰` is discrete, so it is continuous on each slice. -/
theorem runitFun_continuous (A : Obj.{u}) : Continuous (runitFun A) := by
  have hg : Continuous fun p : A.right × OnePoint PUnit.{u + 1} ↦
      p.2.elim (base A) fun _ ↦ p.1 := by
    refine continuous_prod_of_discrete_right.2 fun s ↦ ?_
    cases s with
    | infty => exact continuous_const
    | coe x => exact continuous_id
  have hp : Continuous fun z : Pr A.right S0.right ↦
      ((fromP z).1, fromK (T := OnePoint PUnit.{u + 1}) (fromP z).2) :=
    (pfst A.right S0.right).hom.hom.continuous.prodMk
      (continuous_fromK_s0.comp (psnd A.right S0.right).hom.hom.continuous)
  exact continuous_quot_lift _ (hg.comp hp)

/-- The quotient map `k(A × B) → A ∧ B`, as a morphism of k-spaces. -/
def smashQuot (A B : Obj.{u}) : Pr A.right B.right ⟶ smashK A B :=
  mk (Quot.mk _) continuous_quot_mk

/-- `α` is continuous. -/
theorem assocFun_continuous (A B C : Obj.{u}) : Continuous (assocFun A B C) :=
  continuous_quot_lift _ (tensorQuotLeft _ _ _ _ _ (continuous_quot_mk.comp
    (plift (pfst _ _ ≫ pfst _ _) (plift (pfst _ _ ≫ psnd _ _) (psnd _ _) ≫
      smashQuot B C)).hom.hom.continuous))

/-- `α⁻¹` is continuous. -/
theorem assocInvFun_continuous (A B C : Obj.{u}) : Continuous (assocInvFun A B C) :=
  continuous_quot_lift _ (tensorQuot _ _ _ _ _ (continuous_quot_mk.comp
    (plift (plift (pfst _ _) (psnd _ _ ≫ pfst _ _) ≫ smashQuot A B)
      (psnd _ _ ≫ psnd _ _)).hom.hom.continuous))

/-- `λ⁻¹` is continuous. -/
theorem lunitInvFun_continuous (A : Obj.{u}) : Continuous (lunitInvFun A) :=
  continuous_quot_mk.comp
    (plift (mk (fun _ ↦ s0one) continuous_const) (𝟙 A.right)).hom.hom.continuous

/-- `ρ⁻¹` is continuous. -/
theorem runitInvFun_continuous (A : Obj.{u}) : Continuous (runitInvFun A) :=
  continuous_quot_mk.comp
    (plift (𝟙 A.right) (mk (fun _ ↦ s0one) continuous_const)).hom.hom.continuous

/-- `β` is continuous. -/
theorem braidFun_continuous (A B : Obj.{u}) : Continuous (braidFun A B) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (plift (psnd _ _) (pfst _ _)).hom.hom.continuous)

theorem assocInvFun_assocFun (A B C : Obj.{u}) (q : smashK (smash A B) C) :
    assocInvFun A B C (assocFun A B C q) = q := by
  induction q using smash_ind with
  | h p c =>
    induction p using smash_ind with
    | h a b => rfl

theorem assocFun_assocInvFun (A B C : Obj.{u}) (q : smashK A (smash B C)) :
    assocFun A B C (assocInvFun A B C q) = q := by
  induction q using smash_ind with
  | h a p =>
    induction p using smash_ind with
    | h b c => rfl

theorem lunitInvFun_lunitFun (A : Obj.{u}) (q : smashK S0 A) :
    lunitInvFun A (lunitFun A q) = q := by
  induction q using smash_ind with
  | h s a =>
    rcases s0_cases s with rfl | rfl
    · exact (smk_base_right _).trans (smk_base_left a).symm
    · rfl

theorem runitInvFun_runitFun (A : Obj.{u}) (q : smashK A S0) :
    runitInvFun A (runitFun A q) = q := by
  induction q using smash_ind with
  | h a s =>
    rcases s0_cases s with rfl | rfl
    · exact (smk_base_left _).trans (smk_base_right a).symm
    · rfl

theorem braidFun_braidFun (A B : Obj.{u}) (q : smashK A B) :
    braidFun B A (braidFun A B q) = q := by
  induction q using smash_ind with
  | h a b => rfl

/-- The associator `α : (A ∧ B) ∧ C ≅ A ∧ (B ∧ C)`. -/
def assocIso (A B C : Obj.{u}) : smash (smash A B) C ≅ smash A (smash B C) :=
  bIso (assocFun A B C) (assocInvFun A B C) (assocFun_continuous A B C)
    (assocInvFun_continuous A B C) rfl (assocInvFun_assocFun A B C) (assocFun_assocInvFun A B C)

/-- The left unitor `λ : S⁰ ∧ A ≅ A`. -/
def lunitIso (A : Obj.{u}) : smash S0 A ≅ A :=
  bIso (lunitFun A) (lunitInvFun A) (lunitFun_continuous A) (lunitInvFun_continuous A) rfl
    (lunitInvFun_lunitFun A) fun _ ↦ rfl

/-- The right unitor `ρ : A ∧ S⁰ ≅ A`. -/
def runitIso (A : Obj.{u}) : smash A S0 ≅ A :=
  bIso (runitFun A) (runitInvFun A) (runitFun_continuous A) (runitInvFun_continuous A) rfl
    (runitInvFun_runitFun A) fun _ ↦ rfl

/-- The braiding `β : A ∧ B ≅ B ∧ A`. -/
def braidIso (A B : Obj.{u}) : smash A B ≅ smash B A :=
  bIso (braidFun A B) (braidFun B A) (braidFun_continuous A B) (braidFun_continuous B A) rfl
    (braidFun_braidFun A B) (braidFun_braidFun B A)

/-- Based k-spaces are monoidal under the smash product, with unit `S⁰`. -/
@[instance_reducible] def instMonoidal : MonoidalCategory Obj.{u} where
  tensorObj := smash
  whiskerLeft X _ _ g := smashMap (𝟙 X) g
  whiskerRight f Y := smashMap f (𝟙 Y)
  tensorHom := smashMap
  tensorUnit := S0
  associator := assocIso
  leftUnitor := lunitIso
  rightUnitor := runitIso
  tensorHom_def _ _ := smash_hom_ext fun _ _ ↦ rfl
  id_tensorHom_id _ _ := smash_hom_ext fun _ _ ↦ rfl
  tensorHom_comp_tensorHom _ _ _ _ := smash_hom_ext fun _ _ ↦ rfl
  whiskerLeft_id _ _ := smash_hom_ext fun _ _ ↦ rfl
  id_whiskerRight _ _ := smash_hom_ext fun _ _ ↦ rfl
  associator_naturality _ _ _ := smash_hom_ext fun p _ ↦ by
    induction p using smash_ind with
    | h _ _ => rfl
  leftUnitor_naturality f := smash_hom_ext fun s _ ↦ by
    rcases s0_cases s with rfl | rfl
    · exact (ap_base f).symm
    · rfl
  rightUnitor_naturality f := smash_hom_ext fun _ s ↦ by
    rcases s0_cases s with rfl | rfl
    · exact (ap_base f).symm
    · rfl
  pentagon _ _ _ _ := smash_hom_ext fun p _ ↦ by
    induction p using smash_ind with
    | h p _ =>
      induction p using smash_ind with
      | h _ _ => rfl
  triangle _ _ := smash_hom_ext fun p y ↦ by
    induction p using smash_ind with
    | h x s =>
      rcases s0_cases s with rfl | rfl
      · exact (smk_base_right x).trans (smk_base_left y).symm
      · rfl

/-- Based k-spaces are braided by `[a, b] ↦ [b, a]`. -/
@[instance_reducible] def instBraided : @BraidedCategory Obj.{u} _ instMonoidal :=
  letI := instMonoidal.{u}
  { braiding := braidIso
    braiding_naturality_right := fun _ _ _ _ ↦ smash_hom_ext fun _ _ ↦ rfl
    braiding_naturality_left := fun _ _ ↦ smash_hom_ext fun _ _ ↦ rfl
    hexagon_forward := fun _ _ _ ↦ smash_hom_ext fun p _ ↦ by
      induction p using smash_ind with
      | h _ _ => rfl
    hexagon_reverse := fun _ _ _ ↦ smash_hom_ext fun _ p ↦ by
      induction p using smash_ind with
      | h _ _ => rfl }

/-- Based k-spaces are symmetric monoidal under the smash product. -/
@[instance_reducible] def instSymmetric : @SymmetricCategory Obj.{u} _ instMonoidal :=
  @SymmetricCategory.mk Obj.{u} _ instMonoidal instBraided
    fun X Y ↦ (braidIso X Y).hom_inv_id

/-- `[a, b] = [a', b']` iff the pairs are equal or both lie in the wedge. -/
theorem smashMkEqIff (A B : Obj.{u}) (a a' : A.right) (b b' : B.right) :
    smk a b = smk a' b' ↔ (a = a' ∧ b = b') ∨ (InW A B (ofP a b) ∧ InW A B (ofP a' b')) := by
  constructor
  · intro h
    have key : ∀ x y : Pr A.right B.right, x = y ∨ (InW A B x ∧ InW A B y) →
        ∀ z, (y = z ∨ (InW A B y ∧ InW A B z)) → x = z ∨ (InW A B x ∧ InW A B z) := by
      rintro x y (rfl | ⟨h1, h2⟩) z (rfl | ⟨h3, h4⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h4⟩
    have hg := Quot.eqvGen_exact h
    have hr : ofP a b = ofP a' b' ∨ (InW A B (ofP a b) ∧ InW A B (ofP a' b')) := by
      revert hg
      generalize ofP a b = x
      generalize ofP a' b' = y
      intro hg
      induction hg with
      | rel x y hxy => exact Or.inr hxy
      | refl x => exact Or.inl rfl
      | symm x y _ ih =>
        exact ih.elim (fun e ↦ Or.inl e.symm) fun w ↦ Or.inr ⟨w.2, w.1⟩
      | trans x y z _ _ ih₁ ih₂ => exact key x y ih₁ z ih₂
    rcases hr with e | w
    · exact Or.inl ⟨congrArg (fun z ↦ (fromP z).1) e, congrArg (fun z ↦ (fromP z).2) e⟩
    · exact Or.inr w
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · rfl
    · exact Quot.sound ⟨h1, h2⟩

end KTopStar
