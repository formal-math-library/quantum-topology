import Canon.Lemmas.FactorizationHomology.FinitaryExamples
import Canon.Lemmas.Published5.AnnulusEmbeddings
import Canon.Published5.AnnulusAction
import Canon.Published5.IsotopyIsomorphism.Sanity

/-!
# Tests for the associativity isomorphism of the action of annuli
-/

namespace Published5

namespace AnnulusActionSanity

universe u w

open CategoryTheory FactorizationHomology FactorizationHomology.MarkedPointSurface
open FactorizationHomology.Bridge InfinityCat.OperadicNerve PrTensor CellMap

/-- Value. The annulus is the punctured plane. -/
theorem annulus_eq : annulus.{u} = Surface.puncturedPlane false :=
  rfl

/-- Value. The map `shrink` halves the vectors of length `√3`. -/
theorem shrink_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = √3) : shrink p = (2⁻¹ : ℝ) • p := by
  rw [shrink, OpenPartialHomeomorph.univUnitBall_apply, hp, Real.sq_sqrt (by norm_num),
    show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Value. The map `push` doubles the unit vectors. -/
theorem push_eq {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) : push p = (2 : ℝ) • p := by
  rw [push, hp, inv_one, one_add_one_eq_two]

/-- Value. The map `shrink` fills the open unit disc. -/
theorem range_shrink : Set.range shrink = Metric.ball 0 1 :=
  Set.image_univ.symm.trans OpenPartialHomeomorph.univUnitBall.image_source_eq_target

/-- Value. Off the origin the map `push` fills what lies outside the closed unit disc. -/
theorem image_push : push '' {0}ᶜ = (Metric.closedBall 0 1)ᶜ := by
  ext q
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (lt_add_of_pos_left _ (norm_pos_iff.2 hp)).trans_eq (norm_push hp).symm
  · intro hq
    have h0 : 0 < ‖q‖ := one_pos.trans hq
    have h1 : 0 < 1 - ‖q‖⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
    refine ⟨(1 - ‖q‖⁻¹) • q, smul_ne_zero h1.ne' (norm_pos_iff.1 h0), ?_⟩
    rw [push, norm_smul, Real.norm_of_nonneg h1.le, smul_smul]
    refine Eq.trans (congrArg (· • q) ?_) (one_smul ℝ q)
    have h2 : ‖q‖ - 1 ≠ 0 := (sub_pos.2 hq).ne'
    field_simp
    ring

/-- Property. At each time of the isotopy the first annulus lies around the marked disc and the
second around the first. -/
theorem nested (t : unitInterval) (p : EuclideanSpace ℝ (Fin 2)) {q r : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) (hr : r ≠ 0) :
    ‖AffineMap.lineMap (shrink p) (shrink (shrink p)) t.1‖ <
        ‖AffineMap.lineMap (push (shrink q)) (shrink (push q)) t.1‖ ∧
      ‖AffineMap.lineMap (push (shrink q)) (shrink (push q)) t.1‖ <
        ‖AffineMap.lineMap (push (push r)) (push r) t.1‖ :=
  have h := (isNesting_aroundMaps t).2.2
  ⟨h 0 1 (by decide) rfl p q hq, h 1 2 (by decide) rfl q r hr⟩

section Geometry

variable {F F' : discRings.{u} 2 ⟶ discRings 1} {G : discRings.{u} 1 ⟶ discRings 0}

/-- Property. The embeddings of the action exist. -/
theorem exists_embeddings : (∃ F : discRings.{u} 2 ⟶ discRings 1,
      IsGivenBy F ![(0, id), (1, shrink), (1, push)]) ∧
    (∃ F : discRings.{u} 2 ⟶ discRings 1, IsGivenBy F ![(0, shrink), (0, push), (1, id)]) ∧
    ∃ G : discRings.{u} 1 ⟶ discRings 0, IsGivenBy G ![(0, shrink), (0, push)] :=
  ⟨exists_stack, exists_attachFirst, exists_attach⟩

end Geometry

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {F F' : discRings.{w + 1} 2 ⟶ discRings 1} {G : discRings.{w + 1} 1 ⟶ discRings 0}
  {X Y M : PrOp.Fam.{w} k} {stack first : X ⟶ Y} {act : Y ⟶ M}

/-- Property. Between the composites of the values of a map on marked surfaces there is exactly one
associativity isomorphism. -/
theorem existsUnique (hF : IsGivenBy F ![(0, id), (1, shrink), (1, push)])
    (hF' : IsGivenBy F' ![(0, shrink), (0, push), (1, id)])
    (hG : IsGivenBy G ![(0, shrink), (0, push)])
    (h₁ : 𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF.coversMarks⟩ = PrOp.edge stack)
    (h₂ : 𝔾.app _ ⟨edge F', Mkd2Op.edge_mem F' hF'.coversMarks⟩ = PrOp.edge first)
    (h₃ : 𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG.coversMarks⟩ = PrOp.edge act) :
    ∃! α, IsAnnulusAssociator 𝔾 stack first act α := by
  obtain ⟨γ, hγ⟩ := exists_around hF hF' hG
  obtain ⟨α, hα, hu⟩ := existsUnique_isInducedByIsotopy hF.coversMarks hG.coversMarks
    hF'.coversMarks hG.coversMarks h₁ h₃ h₂ h₃ γ
  refine ⟨α, ⟨F, F', G, γ, hF, hF', hG, hγ, hα⟩, ?_⟩
  rintro β ⟨F₁, F₁', G₁, γ₁, hF₁, hF₁', hG₁, hγ₁, hβ⟩
  obtain rfl := hF.unique hF₁
  obtain rfl := hF'.unique hF₁'
  obtain rfl := hG.unique hG₁
  obtain rfl : γ = γ₁ := Path.ext (funext fun t => (hγ t).unique (hγ₁ t))
  exact hu β hβ

/-- Example. Every map on marked surfaces has an associativity isomorphism between composites of its
values. -/
theorem exists_isAnnulusAssociator (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) :
    ∃ (X Y M : PrOp.Fam.{w} k) (stack first : X ⟶ Y) (act : Y ⟶ M)
      (α : stack ≫ act ⟶ first ≫ act), IsAnnulusAssociator 𝔾 stack first act α := by
  obtain ⟨F, hF⟩ := exists_stack.{w + 1}
  obtain ⟨F', hF'⟩ := exists_attachFirst.{w + 1}
  obtain ⟨G, hG⟩ := exists_attach.{w + 1}
  obtain ⟨γ, hγ⟩ := exists_around hF hF' hG
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  exact ⟨_, _, _, embeddingValue D hF.coversMarks, embeddingValue D hF'.coversMarks,
    embeddingValue D hG.coversMarks, _, F, F', G, γ, hF, hF', hG, hγ,
    (isInducedByIsotopy_iff D hF.coversMarks hG.coversMarks hF'.coversMarks hG.coversMarks γ _).2
      (IsIso.hom_inv_id_assoc _ _)⟩

/-- Value. The morphisms between which the associativity isomorphism goes are composites of the
values at three embeddings: two annuli put in each other, the first of two annuli put around the
marked disc, and one annulus put around it. -/
theorem edges {α : stack ≫ act ⟶ first ≫ act} (h : IsAnnulusAssociator 𝔾 stack first act α) :
    ∃ (F F' : discRings 2 ⟶ discRings 1) (G : discRings 1 ⟶ discRings 0) (hF : CoversMarks F)
      (hF' : CoversMarks F') (hG : CoversMarks G),
      IsGivenBy F ![(0, id), (1, shrink), (1, push)] ∧
      IsGivenBy F' ![(0, shrink), (0, push), (1, id)] ∧
      IsGivenBy G ![(0, shrink), (0, push)] ∧
      𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge stack ∧
      𝔾.app _ ⟨edge F', Mkd2Op.edge_mem F' hF'⟩ = PrOp.edge first ∧
      𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge act := by
  obtain ⟨F, F', G, γ, hF, hF', hG, -, h⟩ := h
  obtain ⟨h₁, h₂, h₃, -, h₄, h₅, h₆, -⟩ := IsotopyIsomorphismSanity.edges h
  exact ⟨F, F', G, h₁, h₃, h₂, hF, hF', hG, h₄, h₆, h₅⟩

section VectorSpaces

open VectorSpaces

variable (K : Type w) [Field K]

/-- `(m, z₁, z₂) ↦ (m, z₁ ⊗ z₂)` for vector spaces. -/
noncomputable abbrev stackTensor :
    TensorHom K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) :=
  tensorHom K _

/-- `(m, z₁, z₂) ↦ (m ⊗ z₁, z₂)` for vector spaces. -/
noncomputable abbrev firstTensor :
    TensorHom K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) :=
  tensorHom K _

/-- `(m, z) ↦ m ⊗ z` for vector spaces. -/
noncomputable abbrev actTensor : TensorHom K (![some 0, some 0] : Fin 2 → Option (Fin 1)) :=
  tensorHom K _

/-- Example. Let the annulus and the marked disc have the category of vector spaces as their value,
with the tensor product as action.  Then the associativity isomorphism sends `m ⊗ (z₁ ⊗ z₂)` to
`(m ⊗ z₁) ⊗ z₂`. -/
theorem vectorSpaces (α : (stackTensor K).hom ≫ (actTensor K).hom ⟶
      (firstTensor K).hom ≫ (actTensor K).hom) :
    IsAnnulusAssociator (tensorTheory K) (stackTensor K).hom (firstTensor K).hom
        (actTensor K).hom α ↔
      ∀ (V : Fin 3 → ModuleCat.{w} K) (x : ∀ i, V i),
        (PrOp.Fam.cellApp α V 0 : (_ : ModuleCat K) ⟶ _)
            ((actTensor K).tuple _ ((stackTensor K).tuple V x) 0) =
          (actTensor K).tuple _ ((firstTensor K).tuple V x) 0 := by
  have key {F F' : discRings.{w + 1} 2 ⟶ discRings 1} {G : discRings.{w + 1} 1 ⟶ discRings 0}
      (hF : IsGivenBy F ![(0, id), (1, shrink), (1, push)])
      (hF' : IsGivenBy F' ![(0, shrink), (0, push), (1, id)])
      (hG : IsGivenBy G ![(0, shrink), (0, push)]) (γ : Path (F ≫ G) (F' ≫ G)) :=
    IsotopyIsomorphismSanity.vectorSpaces (K := K) hF.coversMarks hG.coversMarks hF'.coversMarks
      hG.coversMarks (a := (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)))
      (b := (![some 0, some 0] : Fin 2 → Option (Fin 1)))
      (a' := (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)))
      (b' := (![some 0, some 0] : Fin 2 → Option (Fin 1)))
      (hF.index_eq.trans (funext fun i => by fin_cases i <;> rfl))
      (hG.index_eq.trans (funext fun i => by fin_cases i <;> rfl))
      (hF'.index_eq.trans (funext fun i => by fin_cases i <;> rfl))
      (hG.index_eq.trans (funext fun i => by fin_cases i <;> rfl)) γ α
  constructor
  · rintro ⟨F, F', G, γ, hF, hF', hG, -, h⟩ V x
    exact (key hF hF' hG γ).1 h V x (0 : Fin 1)
  · intro h
    obtain ⟨F, hF⟩ := exists_stack.{w + 1}
    obtain ⟨F', hF'⟩ := exists_attachFirst.{w + 1}
    obtain ⟨G, hG⟩ := exists_attach.{w + 1}
    obtain ⟨γ, hγ⟩ := exists_around hF hF' hG
    refine ⟨F, F', G, γ, hF, hF', hG, hγ, (key hF hF' hG γ).2 fun V x (p : Fin 1) => ?_⟩
    obtain rfl := Subsingleton.elim 0 p
    exact h V x

end VectorSpaces

end AnnulusActionSanity

end Published5
