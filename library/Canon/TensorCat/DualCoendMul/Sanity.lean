import Canon.TensorCat.CoendAntipode
import Canon.TensorCat.DualCoendMul
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.LegFamily
import Canon.CategoryTheory.Monoidal.Ribbon.Coend.Sanity
import Canon.Lemmas.TensorCat.CrossedDualCoend
import Mathlib.Data.Fintype.Perm

/-!
# Tests of the multiplication of the coend of `X ⊗ X∨`

* Either of the two families of equations characterises the multiplication, and the
  multiplication is unique when tensoring on either side is a left adjoint.
* The two braids of four strands differ by the braiding and its transpose, which a dinatural
  family does not see.
* Finite-dimensional complex vector spaces: the coend is the unit object, and its
  multiplication is the unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`, and nothing else.
* Crossed sets of a group `G`, where the braiding is not symmetric: the coend is the crossed
  set of the pairs `(s, c)` of elements of `G`, and its multiplication is the partial product
  `(s₁, c₁) (s₂, c₂) = (s₂ s₁, c₁)`, defined when `c₂ = s₁ c₁ s₁⁻¹`, and nothing else; it is
  associative, and for the symmetric group on three letters the opposite product fails.
* In every rigid braided category the coend has exactly one multiplication, which is associative,
  with the component `i_𝟙` as its unit.
-/

namespace TensorCat.DualCoendMulSanity

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {hF : IsDualCoend ι F i}

/-- The equations (1.2.2), for all `L` and `M`, are equivalent to the two families together. -/
theorem isDualCoendMul_iff_forall_LM (m : F ⊗ F ⟶ F) :
    IsDualCoendMul ι hF m ↔ ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M) :=
  isDualCoendMul_iff_LM m

/-- The equations (1.2.3), for all `L` and `M`, are equivalent to the two families together. -/
theorem isDualCoendMul_iff_forall_ML (m : F ⊗ F ⟶ F) :
    IsDualCoendMul ι hF m ↔ ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L) :=
  isDualCoendMul_iff_ML m

/-- The coend has at most one multiplication when the morphisms `i_L ⊗ i_M` are jointly
epimorphic. -/
theorem eq_of_isDualCoendMul (hFF : ∀ ⦃Z : D⦄ (a b : F ⊗ F ⟶ Z),
      (∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) → a = b)
    {m m' : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m)
    (hm' : IsDualCoendMul ι hF m') : m' = m :=
  hm.eq_of_LM hFF fun L M => (hm' L M).1

/-- The coend has at most one multiplication when tensoring with an object of `Ĉ` on either
side is a left adjoint, as in a closed braided cocompletion. -/
theorem eq_of_isDualCoendMul_of_isLeftAdjoint [∀ X : D, (tensorLeft X).IsLeftAdjoint]
    [∀ X : D, (tensorRight X).IsLeftAdjoint] {m m' : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul ι hF m) (hm' : IsDualCoendMul ι hF m') : m' = m :=
  eq_of_isDualCoendMul hF.tensorHom_jointly_epi hm hm'

/-- The equations (1.2.2) on their own determine the multiplication, tensoring on either
side being a left adjoint. -/
theorem eq_of_forall_LM [∀ X : D, (tensorLeft X).IsLeftAdjoint]
    [∀ X : D, (tensorRight X).IsLeftAdjoint] {m m' : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m)
    (hm' : ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m' = μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M)) : m' = m :=
  hm.eq_of_LM hF.tensorHom_jointly_epi hm'

/-- The equations (1.2.3) on their own determine the multiplication, tensoring on either
side being a left adjoint. -/
theorem eq_of_forall_ML [∀ X : D, (tensorLeft X).IsLeftAdjoint]
    [∀ X : D, (tensorRight X).IsLeftAdjoint] {m m' : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m)
    (hm' : ∀ L M : C,
      (i L ⊗ₘ i M) ≫ m' = μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L)) : m' = m :=
  hm.eq_of_ML hF.tensorHom_jointly_epi hm'

omit [MonoidalCategory D] [ι.Monoidal] in
/-- The right-hand sides of (1.2.2) and (1.2.3) agree for the morphisms `i_L` of a coend. -/
theorem map_dualCoendBraidLM_comp_eq (h : IsDualCoend ι F i) (L M : C) :
    ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M) = ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L) :=
  h.1.map_dualCoendBraidLM_comp L M

/-- The braid of (1.2.3) becomes the braid of (1.2.2) when `c_{L,M}⁻¹` is applied to
`M ⊗ L` and the transpose of `c_{L,M}` to `(M ⊗ L)∨`. -/
theorem dualCoendBraidML_comp_braiding (L M : C) :
    dualCoendBraidML L M ≫ (β_ L M).inv ▷ (ᘁ(M ⊗ L)) ≫
      (L ⊗ M) ◁ leftAdjointMate (β_ L M).hom = dualCoendBraidLM L M :=
  dualCoendBraidML_comp L M

end General

section Vect

open CategoryTheory.RibbonCoendSanity

attribute [local instance] TiedVect.rigidV

/-- In finite-dimensional complex vector spaces the unit object, with the evaluations
`ev_L : L ⊗ L∨ ⟶ 𝟙`, is the coend `∫ X ⊗ X∨`. -/
theorem isDualCoend_vect :
    IsDualCoend (𝟭 TiedVect.V) (𝟙_ TiedVect.V) fun L => ε_ (ᘁL : TiedVect.V) L :=
  (isDualCoend_id_iff_isColimit (TiedPrep.evCowedge TiedVect.V)).2
    ⟨TiedVect.isColimit_evCowedge⟩

/-- The morphisms `ev_L ⊗ ev_M` are jointly epimorphic: `ev_𝟙 ⊗ ev_𝟙` is an isomorphism. -/
theorem tensorHom_evaluation_jointly_epi ⦃Z : TiedVect.V⦄
    (a b : 𝟙_ TiedVect.V ⊗ 𝟙_ TiedVect.V ⟶ Z)
    (h : ∀ L M : TiedVect.V, (ε_ (ᘁL : TiedVect.V) L ⊗ₘ ε_ (ᘁM : TiedVect.V) M) ≫ a =
      (ε_ (ᘁL : TiedVect.V) L ⊗ₘ ε_ (ᘁM : TiedVect.V) M) ≫ b) : a = b := by
  have key : ∀ {X : TiedVect.V} (f : X ⟶ 𝟙_ TiedVect.V) [IsIso f],
      (f ⊗ₘ f) ≫ a = (f ⊗ₘ f) ≫ b → a = b := fun f _ e => (cancel_epi _).1 e
  exact @key _ _ TiedVect.isIso_leg_unit (h (𝟙_ TiedVect.V) (𝟙_ TiedVect.V))

/-- The multiplication of the coend of finite-dimensional complex vector spaces is the
unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`, the product of scalars, and nothing else. -/
theorem isDualCoendMul_vect_iff (m : 𝟙_ TiedVect.V ⊗ 𝟙_ TiedVect.V ⟶ 𝟙_ TiedVect.V) :
    IsDualCoendMul (𝟭 TiedVect.V) isDualCoend_vect m ↔
      m = (λ_ (𝟙_ TiedVect.V)).hom := by
  have key : IsDualCoendMul (𝟭 TiedVect.V) isDualCoend_vect
      (λ_ (𝟙_ TiedVect.V)).hom :=
    (isDualCoendMul_iff_LM _).2 fun L M => by
      rw [TiedVect.isMul_left L M]
      simp [dualCoendBraidLM]
  exact ⟨fun h => tensorHom_evaluation_jointly_epi _ _ fun L M =>
    (h L M).1.trans (key L M).1.symm, fun h => h ▸ key⟩

end Vect

section Crossed

open CrossedRel

/-- Crossed sets: the braid of (1.2.2) on points. The point `l'` of `L∨` crosses the points
`x` of `M` and `x'` of `M∨` and acts on both by its degree, the inverse of the degree of
`l'` in `L`. -/
theorem rel_dualCoendBraidLM {G : Type} [Group G] (L M : CrossedRel G) (l l' : L.α) (x x' : M.α)
    (q : (L.α × M.α) × (L.α × M.α)) :
    Hom.rel (dualCoendBraidLM L M) (((l, l'), (x, x')) : (L.α × L.α) × (M.α × M.α)) q ↔
      q = ((l, (L.deg l')⁻¹ • x), (l', (L.deg l')⁻¹ • x')) := by
  simp only [dualCoendBraidLM, rel_comp, rel_whiskerLeft, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, rel_leftDualTensorIso_inv, exists_tensor,
    exists_eq_left']
  have hdeg : (ᘁL : CrossedRel G).deg l' = (L.deg l')⁻¹ := rfl
  rw [hdeg]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, h⟩, _, _, _, _, ⟨rfl, h'⟩, h₁, h₂⟩
    obtain ⟨h₃, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ : (L.deg l')⁻¹ • x = _ ∧ (L.deg l')⁻¹ • x' = _ := Prod.mk.inj h₃
    obtain ⟨rfl, h₄⟩ := Prod.mk.inj h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₄
    exact Prod.ext h₁.symm h₂
  · rintro rfl
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, _, _, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Crossed sets: the braid of (1.2.3) on points. The points `l` of `L` and `l'` of `L∨`
cross the point `x` of `M` and act on it by the degree of the pair. -/
theorem rel_dualCoendBraidML {G : Type} [Group G] (L M : CrossedRel G) (l l' : L.α) (x x' : M.α)
    (q : (M.α × L.α) × (M.α × L.α)) :
    Hom.rel (dualCoendBraidML L M) (((l, l'), (x, x')) : (L.α × L.α) × (M.α × M.α)) q ↔
      q = (((L.deg l * (L.deg l')⁻¹) • x, l), (x', l')) := by
  simp only [dualCoendBraidML, rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_braiding_hom, rel_leftDualTensorIso_inv, exists_tensor,
    exists_eq_left']
  have hdeg : (L ⊗ (ᘁL : CrossedRel G)).deg ((l, l') : L.α × L.α) =
      L.deg l * (L.deg l')⁻¹ := rfl
  rw [hdeg]
  constructor
  · rintro ⟨_, _, _, _, ⟨h, rfl⟩, _, _, _, _, ⟨h', rfl⟩, h₁, h₂⟩
    obtain ⟨rfl, h₃⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
    obtain ⟨h₄, rfl⟩ := Prod.mk.inj h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₄
    exact Prod.ext h₁.symm h₂
  · rintro rfl
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, _, _, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Crossed sets: the right-hand side of (1.2.2) on points. -/
theorem rel_dualCoendBraidLM_comp_leftCoendι {G : Type} [Group G] (L M : CrossedRel G)
    (l l' : L.α) (x x' : M.α) (q : CoendPt G) :
    Hom.rel (dualCoendBraidLM L M ≫ leftCoendι (L ⊗ M))
        (((l, l'), (x, x')) : (L.α × L.α) × (M.α × M.α)) q ↔
      q.base = M.deg x' * L.deg l' ∧ l = q.move • l' ∧
        x = (L.deg l' * q.move * (L.deg l')⁻¹) • x' := by
  simp only [rel_comp, rel_dualCoendBraidLM, exists_eq_left]
  rw [rel_leftCoendι (L ⊗ M) (l, (L.deg l')⁻¹ • x) (l', (L.deg l')⁻¹ • x') q]
  have hdeg : (L ⊗ M).deg ((l', (L.deg l')⁻¹ • x') : L.α × M.α) = M.deg x' * L.deg l' := by
    change L.deg l' * M.deg ((L.deg l')⁻¹ • x') = _
    rw [M.deg_smul]
    group
  rw [hdeg]
  constructor
  · rintro ⟨hb, hm⟩
    have h₁ : l = q.move • l' := congrArg Prod.fst hm
    have h₂ : (L.deg l')⁻¹ • x = q.move • (L.deg l')⁻¹ • x' := congrArg Prod.snd hm
    refine ⟨hb, h₁, ?_⟩
    rw [mul_smul, mul_smul, ← h₂, smul_inv_smul]
  · rintro ⟨hb, hl, hx⟩
    refine ⟨hb, Prod.ext hl ?_⟩
    change (L.deg l')⁻¹ • x = q.move • (L.deg l')⁻¹ • x'
    rw [hx, mul_smul, mul_smul, inv_smul_smul]

/-- Crossed sets of a group `G`, with the relations between them. The coend `∫ X ⊗ X∨` is the
crossed set of the pairs `(s, c)` of elements of `G`, and `i_V` relates a point `v` of `V` and
a point `d` of `V∨` to the pairs `(s, c)` with `s` the degree of `d` in `V` and `v = c • d`.
A morphism `m` is the multiplication of the coend exactly when it relates `(s₁, c₁)` and
`(s₂, c₂)` to `(s₂ s₁, c₁)` if `c₂ = s₁ c₁ s₁⁻¹`, and to nothing else. -/
theorem isDualCoendMul_crossed_iff {G : Type} [Group G]
    (m : leftCoend G ⊗ leftCoend G ⟶ leftCoend G) :
    (∀ (V : CrossedRel G) (v d : V.α) (q : CoendPt G),
      Hom.rel (leftCoendι V) ((v, d) : V.α × V.α) q ↔ q.base = V.deg d ∧ v = q.move • d) ∧
    (IsDualCoendMul (𝟭 (CrossedRel G)) isDualCoend_leftCoend m ↔
      ∀ p₁ p₂ q : CoendPt G, Hom.rel m ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
        p₂.move = p₁.base * p₁.move * p₁.base⁻¹ ∧ q = ⟨p₂.base * p₁.base, p₁.move⟩) := by
  refine ⟨fun V v d q => Iff.rfl, ?_⟩
  rw [isDualCoendMul_iff_LM]
  constructor
  · intro hm p₁ p₂ q
    have h := congrArg
      (fun f => Hom.rel f (((p₁.move, 1), (p₂.move, 1)) : (G × G) × (G × G)) q)
      (hm (orbit p₁.base) (orbit p₂.base))
    simp only [Functor.LaxMonoidal.id_μ, Functor.id_map, Functor.id_obj, Category.id_comp,
      eq_iff_iff] at h
    rw [rel_leftCoendι_tensorHom_comp, rel_dualCoendBraidLM_comp_leftCoendι] at h
    rw [h]
    simp only [smul_eq_mul, mul_one, one_mul, inv_one]
    constructor
    · rintro ⟨hb, hm₁, hm₂⟩
      exact ⟨by rw [hm₂, hm₁], CoendPt.ext hb hm₁.symm⟩
    · rintro ⟨h₁, rfl⟩
      exact ⟨rfl, rfl, h₁⟩
  · intro hm L M
    obtain rfl : m = leftCoendMul := hom_ext fun p q => by
      obtain ⟨p₁, p₂⟩ := p
      exact hm p₁ p₂ q
    refine hom_ext fun p q => ?_
    obtain ⟨⟨l, l'⟩, ⟨x, x'⟩⟩ := p
    simp only [Functor.LaxMonoidal.id_μ, Functor.id_map, Functor.id_obj, Category.id_comp]
    rw [rel_dualCoendBraidLM_comp_leftCoendι]
    simp only [rel_comp, rel_tensorHom, exists_tensor, rel_leftCoendMul, rel_leftCoendι]
    constructor
    · rintro ⟨p₁, p₂, ⟨⟨hb₁, hm₁⟩, ⟨hb₂, hm₂⟩⟩, hc, rfl⟩
      refine ⟨?_, hm₁, ?_⟩
      · rw [← hb₁, ← hb₂]
      · rw [hm₂, hc, hb₁]
    · rintro ⟨hb, hl, hx⟩
      exact ⟨⟨L.deg l', q.move⟩, ⟨M.deg x', L.deg l' * q.move * (L.deg l')⁻¹⟩,
        ⟨⟨rfl, hl⟩, ⟨rfl, hx⟩⟩, rfl, CoendPt.ext hb rfl⟩

/-- The multiplication of the coend of crossed sets is associative. -/
theorem isDualCoendMul_crossed_assoc {G : Type} [Group G]
    {m : leftCoend G ⊗ leftCoend G ⟶ leftCoend G}
    (hm : IsDualCoendMul (𝟭 (CrossedRel G)) isDualCoend_leftCoend m) :
    m ▷ leftCoend G ≫ m =
      (α_ (leftCoend G) (leftCoend G) (leftCoend G)).hom ≫ leftCoend G ◁ m ≫ m := by
  have h := (isDualCoendMul_crossed_iff m).2.1 hm
  refine hom_ext fun p q => ?_
  obtain ⟨⟨p₁, p₂⟩, p₃⟩ := p
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, exists_tensor,
    exists_eq_left', h]
  constructor
  · rintro ⟨_, _, ⟨⟨h₁, rfl⟩, rfl⟩, h₂, rfl⟩
    change p₃.move = p₂.base * p₁.base * p₁.move * (p₂.base * p₁.base)⁻¹ at h₂
    refine ⟨p₁, ⟨p₃.base * p₂.base, p₂.move⟩, ⟨rfl, ?_, rfl⟩, h₁, CoendPt.ext ?_ rfl⟩
    · rw [h₂, h₁]
      group
    · exact (mul_assoc _ _ _).symm
  · rintro ⟨_, _, ⟨rfl, h₁, rfl⟩, h₂, rfl⟩
    change p₂.move = p₁.base * p₁.move * p₁.base⁻¹ at h₂
    refine ⟨⟨p₂.base * p₁.base, p₁.move⟩, p₃, ⟨⟨h₂, rfl⟩, rfl⟩, ?_, CoendPt.ext ?_ rfl⟩
    · change p₃.move = p₂.base * p₁.base * p₁.move * (p₂.base * p₁.base)⁻¹
      rw [h₁, h₂]
      group
    · exact mul_assoc _ _ _

/-- For the symmetric group on three letters, the opposite product, the product of the coend
of crossed sets after the braiding of the coend with itself, is not the multiplication: it
sends `(s₁, 1)` and `(s₂, 1)` to `(s₁ s₂, 1)`. -/
theorem not_isDualCoendMul_braiding_comp :
    ¬ IsDualCoendMul (𝟭 (CrossedRel (Equiv.Perm (Fin 3)))) isDualCoend_leftCoend
      ((β_ (leftCoend (Equiv.Perm (Fin 3))) (leftCoend (Equiv.Perm (Fin 3)))).hom ≫
        leftCoendMul) := by
  intro h
  have h' := ((isDualCoendMul_crossed_iff _).2.1 h) ⟨Equiv.swap 0 1, 1⟩ ⟨Equiv.swap 1 2, 1⟩
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 1⟩
  have hL : Hom.rel ((β_ (leftCoend (Equiv.Perm (Fin 3)))
      (leftCoend (Equiv.Perm (Fin 3)))).hom ≫ leftCoendMul)
      (((⟨Equiv.swap 0 1, 1⟩ : CoendPt (Equiv.Perm (Fin 3))), (⟨Equiv.swap 1 2, 1⟩ :
        CoendPt (Equiv.Perm (Fin 3)))) : CoendPt (Equiv.Perm (Fin 3)) ×
        CoendPt (Equiv.Perm (Fin 3))) ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 1⟩ :=
    ⟨((⟨Equiv.swap 1 2, 1⟩ : CoendPt (Equiv.Perm (Fin 3))), (⟨Equiv.swap 0 1, 1⟩ :
        CoendPt (Equiv.Perm (Fin 3)))), Prod.ext (by decide) rfl, by decide, rfl⟩
  have h₂ := congrArg CoendPt.base (h'.1 hL).2
  revert h₂
  decide

end Crossed

end TensorCat.DualCoendMulSanity

namespace ComplementaryLemmas.CoendMultiplication

open CategoryTheory MonoidalCategory TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Unit

variable [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

omit [BraidedCategory C] in
/-- The unit of the coend is its component `i_𝟙`, on `𝟙 ≅ 𝟙 ⊗ 𝟙∨`. -/
theorem coendUnit_eq :
    letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
    coendUnit (𝟭 C) i = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (leftDualUnitIso C).inv ≫ i (𝟙_ C) := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  have h : η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom = (leftDualUnitIso C).inv := by
    refine ExactPairing.AreMates.ext (g := 𝟙 (𝟙_ C)) ?_ areMates_leftDualUnitIso_inv rfl
    have h1 := ExactPairing.coevaluation_evaluation (ᘁ(𝟙_ C) : C) (𝟙_ C)
    have h2 : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    calc 𝟙_ C ◁ (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom) ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
        = (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (ρ_ _).hom := by monoidal
      _ = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (𝟙_ C) := by
        rw [h1, h2]
        monoidal
  rw [coendUnit, ← h]
  simp
  monoidal

/-- The unit of the coend is a unit on the left of its multiplication. -/
theorem coendUnit_mul (hF : IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) : coendUnit (𝟭 C) i ▷ F ≫ m = (λ_ F).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  refine hF.isLegFamily.left_hom_ext fun X => ?_
  have h1 : (i (𝟙_ C) ⊗ₘ i X) ≫ m = dualCoendBraidLM (𝟙_ C) X ≫ i (𝟙_ C ⊗ X) := by
    simpa using (hm (𝟙_ C) X).1
  have h2 : (ᘁ(λ_ X).hom) = (ρ_ (ᘁX : C)).inv ≫ (ᘁX : C) ◁ (leftDualUnitIso C).inv ≫
      (leftDualTensorIso (𝟙_ C) X).inv := by
    rw [leftDualTensorIso_hom_left_unitality]
    simp
  have h3 : (λ_ X).hom ▷ (ᘁX : C) ≫ i X = (𝟙_ C ⊗ X) ◁ (ᘁ(λ_ X).hom) ≫ i (𝟙_ C ⊗ X) :=
    hF.1 (λ_ X).hom
  calc 𝟙_ C ◁ i X ≫ coendUnit (𝟭 C) i ▷ F ≫ m
      = 𝟙 _ ⊗≫ 𝟙_ C ◁ ((leftDualUnitIso C).inv ▷ (X ⊗ (ᘁX : C))) ⊗≫ (i (𝟙_ C) ⊗ₘ i X) ≫ m := by
        rw [whisker_exchange_assoc, coendUnit_eq, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ ((leftDualUnitIso C).inv ▷ (X ⊗ (ᘁX : C)) ≫
          (β_ (ᘁ(𝟙_ C) : C) (X ⊗ (ᘁX : C))).hom) ⊗≫
            (𝟙_ C ⊗ X) ◁ (leftDualTensorIso (𝟙_ C) X).inv ≫ i (𝟙_ C ⊗ X) := by
        rw [h1, dualCoendBraidLM]
        monoidal
    _ = (α_ _ _ _).inv ≫ (𝟙_ C ⊗ X) ◁ (ᘁ(λ_ X).hom) ≫ i (𝟙_ C ⊗ X) := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, h2]
        monoidal
    _ = 𝟙_ C ◁ i X ≫ (λ_ F).hom := by
        rw [← h3, leftUnitor_naturality]
        monoidal

/-- The unit of the coend is a unit on the right of its multiplication. -/
theorem mul_coendUnit (hF : IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) : F ◁ coendUnit (𝟭 C) i ≫ m = (ρ_ F).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  rw [← cancel_epi (ρ_ F).inv, Iso.inv_hom_id]
  refine hF.isLegFamily.hom_ext fun X => ?_
  have h1 : (i X ⊗ₘ i (𝟙_ C)) ≫ m = dualCoendBraidLM X (𝟙_ C) ≫ i (X ⊗ 𝟙_ C) := by
    simpa using (hm X (𝟙_ C)).1
  have h2 : (ᘁ(ρ_ X).hom) = (λ_ (ᘁX : C)).inv ≫ (leftDualUnitIso C).inv ▷ (ᘁX : C) ≫
      (leftDualTensorIso X (𝟙_ C)).inv := by
    rw [leftDualTensorIso_hom_right_unitality]
    simp
  have h3 : (ρ_ X).hom ▷ (ᘁX : C) ≫ i X = (X ⊗ 𝟙_ C) ◁ (ᘁ(ρ_ X).hom) ≫ i (X ⊗ 𝟙_ C) :=
    hF.1 (ρ_ X).hom
  calc i X ≫ (ρ_ F).inv ≫ F ◁ coendUnit (𝟭 C) i ≫ m
      = (ρ_ _).inv ≫ (X ⊗ (ᘁX : C)) ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (leftDualUnitIso C).inv) ≫
          (i X ⊗ₘ i (𝟙_ C)) ≫ m := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, coendUnit_eq,
          MonoidalCategory.tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ᘁX : C) ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (leftDualUnitIso C).inv) ≫
          (β_ (ᘁX : C) (𝟙_ C ⊗ (ᘁ(𝟙_ C) : C))).hom) ⊗≫
            (X ⊗ 𝟙_ C) ◁ (leftDualTensorIso X (𝟙_ C)).inv ≫ i (X ⊗ 𝟙_ C) := by
        rw [h1, dualCoendBraidLM]
        monoidal
    _ = (ρ_ X).inv ▷ (ᘁX : C) ≫ (X ⊗ 𝟙_ C) ◁ (ᘁ(ρ_ X).hom) ≫ i (X ⊗ 𝟙_ C) := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, h2]
        monoidal
    _ = i X ≫ 𝟙 F := by
        rw [← h3, inv_hom_whiskerRight_assoc, Category.comp_id]

end Unit

section Algebra

variable [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- In a rigid braided category the coend has exactly one multiplication. -/
theorem existsUnique_isDualCoendMul (hF : IsDualCoend (𝟭 C) F i) :
    ∃! m : F ⊗ F ⟶ F, IsDualCoendMul (𝟭 C) hF m := by
  obtain ⟨m, hm⟩ := hF.exists_isDualCoendMul
  exact ⟨m, hm, fun m' hm' => hF.isLegFamily.pair_hom_ext fun X Y =>
    (hm' X Y).1.trans (hm X Y).1.symm⟩

omit [BraidedCategory C] in
/-- Morphisms out of `F ⊗ F ⊗ F` are determined by the components of the coend. -/
theorem triple_hom_ext (hi : IsLegFamily i) {Z : C} {a b : (F ⊗ F) ⊗ F ⟶ Z}
    (h : ∀ L M N : C, ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ a = ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ b) : a = b := by
  rw [← cancel_epi (α_ F F F).inv]
  refine hi.right_hom_ext fun L => ?_
  rw [← cancel_epi (α_ _ F F).hom]
  refine hi.middle_hom_ext fun M => hi.left_hom_ext fun N => ?_
  have e : ∀ c : (F ⊗ F) ⊗ F ⟶ Z, ((L ⊗ (ᘁL : C)) ⊗ (M ⊗ (ᘁM : C))) ◁ i N ≫
      ((L ⊗ (ᘁL : C)) ◁ i M) ▷ F ≫ (α_ _ F F).hom ≫ i L ▷ (F ⊗ F) ≫ (α_ F F F).inv ≫ c =
      ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ c := fun c => by
    simp only [MonoidalCategory.tensorHom_def']
    monoidal
  rw [e, e, h]

/-- The braids that multiply three components are the same for both ways to group them. -/
theorem braid_assoc (L M N : C) :
    dualCoendBraidLM L M ▷ (N ⊗ (ᘁN : C)) ≫ dualCoendBraidLM (L ⊗ M) N =
    (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendBraidLM M N ≫ dualCoendBraidLM L (M ⊗ N) ≫
      (α_ L M N).inv ▷ (ᘁ(L ⊗ M ⊗ N) : C) ≫ ((L ⊗ M) ⊗ N) ◁ (ᘁ(α_ L M N).hom) := by
  have h : (leftDualTensorIso L (M ⊗ N)).inv ≫ (ᘁ(α_ L M N).hom) =
      (leftDualTensorIso M N).hom ▷ (ᘁL : C) ≫ (α_ _ _ _).hom ≫
        (ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫ (leftDualTensorIso (L ⊗ M) N).inv := by
    have h1 := leftDualTensorIso_hom_associativity L M N
    rw [Iso.inv_comp_eq]
    simp [← reassoc_of% h1]
  calc dualCoendBraidLM L M ▷ (N ⊗ (ᘁN : C)) ≫ dualCoendBraidLM (L ⊗ M) N
      = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
          (L ⊗ M) ◁ ((leftDualTensorIso L M).inv ▷ (N ⊗ (ᘁN : C)) ≫
            (β_ (ᘁ(L ⊗ M) : C) (N ⊗ (ᘁN : C))).hom) ⊗≫
          ((L ⊗ M) ⊗ N) ◁ (leftDualTensorIso (L ⊗ M) N).inv := by
        rw [dualCoendBraidLM, dualCoendBraidLM]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
          (L ⊗ M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) (N ⊗ (ᘁN : C))).hom ⊗≫
          (L ⊗ M) ◁ ((β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ▷ (ᘁL : C)) ⊗≫
          ((L ⊗ M) ⊗ N) ◁ ((ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫
            (leftDualTensorIso (L ⊗ M) N).inv) := by
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (N ⊗ (ᘁN : C))) ⊗≫
          (L ⊗ M ⊗ (ᘁM : C)) ◁ (β_ (ᘁL : C) (N ⊗ (ᘁN : C))).hom ⊗≫
          (L ⊗ M) ◁ ((β_ (ᘁM : C) (N ⊗ (ᘁN : C))).hom ▷ (ᘁL : C)) ⊗≫
          ((L ⊗ M) ⊗ N) ◁ ((leftDualTensorIso M N).inv ▷ (ᘁL : C) ≫
            (leftDualTensorIso M N).hom ▷ (ᘁL : C) ≫ (α_ _ _ _).hom ≫
              (ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫ (leftDualTensorIso (L ⊗ M) N).inv) := by
        rw [inv_hom_whiskerRight_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) ((M ⊗ (ᘁM : C)) ⊗ (N ⊗ (ᘁN : C)))).hom ≫
          dualCoendBraidLM M N ▷ (ᘁL : C)) ⊗≫
          ((L ⊗ M) ⊗ N) ◁ ((leftDualTensorIso M N).hom ▷ (ᘁL : C) ≫ (α_ _ _ _).hom ≫
            (ᘁN : C) ◁ (leftDualTensorIso L M).inv ≫ (leftDualTensorIso (L ⊗ M) N).inv) := by
        rw [BraidedCategory.braiding_tensor_right_hom (ᘁL : C) (M ⊗ (ᘁM : C)), dualCoendBraidLM]
        monoidal
    _ = _ := by
        have h2 : dualCoendBraidLM L (M ⊗ N) = (α_ _ _ _).hom ≫
          L ◁ (β_ (ᘁL : C) ((M ⊗ N) ⊗ (ᘁ(M ⊗ N) : C))).hom ≫ L ◁ (α_ _ _ _).hom ≫
            (α_ _ _ _).inv ≫ (L ⊗ M ⊗ N) ◁ (leftDualTensorIso L (M ⊗ N)).inv := rfl
        rw [← h, ← BraidedCategory.braiding_naturality_right, h2]
        monoidal

/-- The multiplication of the coend is associative. -/
theorem mul_assoc (hF : IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) : m ▷ F ≫ m = (α_ F F F).hom ≫ F ◁ m ≫ m := by
  have hm' : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ m = dualCoendBraidLM X Y ≫ i (X ⊗ Y) := fun X Y => by
    simpa using (hm X Y).1
  refine triple_hom_ext hF.isLegFamily fun L M N => ?_
  have hdin : (α_ L M N).hom ▷ (ᘁ(L ⊗ M ⊗ N) : C) ≫ i (L ⊗ M ⊗ N) =
      ((L ⊗ M) ⊗ N) ◁ (ᘁ(α_ L M N).hom) ≫ i ((L ⊗ M) ⊗ N) := hF.1 (α_ L M N).hom
  calc ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ m ▷ F ≫ m
      = ((i L ⊗ₘ i M) ≫ m) ▷ (N ⊗ (ᘁN : C)) ≫ F ◁ i N ≫ m := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc]
        simp
    _ = dualCoendBraidLM L M ▷ (N ⊗ (ᘁN : C)) ≫ dualCoendBraidLM (L ⊗ M) N ≫
          i ((L ⊗ M) ⊗ N) := by
        rw [hm' L M, ← hm' (L ⊗ M) N, MonoidalCategory.tensorHom_def, comp_whiskerRight]
        simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendBraidLM M N ≫ dualCoendBraidLM L (M ⊗ N) ≫
          i (L ⊗ M ⊗ N) := by
        rw [reassoc_of% braid_assoc L M N, ← hdin, inv_hom_whiskerRight_assoc]
    _ = ((i L ⊗ₘ i M) ⊗ₘ i N) ≫ (α_ F F F).hom ≫ F ◁ m ≫ m := by
        rw [← hm' L (M ⊗ N), MonoidalCategory.tensorHom_def', Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← hm' M N, associator_naturality_assoc,
          MonoidalCategory.tensorHom_def' (i L)]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]

end Algebra

end ComplementaryLemmas.CoendMultiplication
