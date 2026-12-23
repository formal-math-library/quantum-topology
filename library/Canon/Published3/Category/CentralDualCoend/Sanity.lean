/-
Tests for the coend of `b ⊗ b*` as a half-braided algebra.
-/
import Canon.Lemmas.Links.Coend.CentralCoend
import Canon.Lemmas.Links.Coend.CrossedHalfBraiding
import Canon.Lemmas.Links3.Category.VecGCentralCoend
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.VecG.CoendAntipodeMatrix
import Canon.Published3.Category.CentralDualCoend
import Canon.TensorCat.DualCoendMul.Sanity

/-!
# The coend of `b ⊗ b*` as a half-braided algebra, tested

* In a rigid category every coend carries exactly one unit, one multiplication and one half-braiding
  of this kind, and two such objects of the Drinfeld centre are isomorphic by exactly one
  isomorphism that respects the components.
* The half-braiding in the other direction is the mirror picture: `x` leaves on the left.
* The object is free on the unit object: its morphisms in the Drinfeld centre to an object `Y` are
  the morphisms `𝟙 ⟶ Y` of the category, through the unit of the coend.  After this unit the
  half-braiding is the universal coaction of the coend.
* Example: the vector spaces graded by a finite group.  There the half-braiding that fixes the basis
  vectors of the coend is another one.
* Example: the crossed sets of a group `G`, where the coend consists of the pairs `(s, c)` of
  elements of `G` and the half-braiding is `((s, c), u) ↦ (c • u, (|u|⁻¹ s, c))`.  The half-braiding
  from the braiding of crossed sets is another one.
-/

noncomputable section

namespace Published3.CentralDualCoendSanity

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {Z : TensorCat.DrinfeldCenter C} {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ (forget C).obj Z}
  {u : 𝟙_ C ⟶ (forget C).obj Z} {m : (forget C).obj Z ⊗ (forget C).obj Z ⟶ (forget C).obj Z}

/-- In a rigid category a coend has exactly one half-braiding, unit and multiplication of this
kind. -/
theorem existsUnique_isCentralDualCoend {L : C} {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L}
    (h : IsDualCoend (𝟭 C) L i) :
    ∃! s : HalfBraiding L × (𝟙_ C ⟶ L) × (L ⊗ L ⟶ L),
      IsCentralDualCoend (DrinfeldCenter.mk L s.1) i s.2.1 s.2.2 := by
  obtain ⟨β, hβ, hu⟩ := DualCoend.existsUnique_halfBraiding h
  obtain ⟨m, hm⟩ := h.exists_isDualCoendMul
  refine ⟨(β, coendUnit (𝟭 C) i, m), ⟨h, rfl, hm, hβ⟩, ?_⟩
  rintro ⟨β', u', m'⟩ h'
  exact Prod.ext (hu β' h'.4) (Prod.ext h'.2 (h.pair_hom_ext fun X Y =>
    (h'.3 X Y).1.trans (hm X Y).1.symm))

/-- Two such objects are isomorphic in the Drinfeld centre by exactly one isomorphism that carries
the components of the first to those of the second. -/
theorem existsUnique_iso {Z' : TensorCat.DrinfeldCenter C}
    {i' : ∀ b : C, b ⊗ (ᘁb : C) ⟶ (forget C).obj Z'} {u' : 𝟙_ C ⟶ (forget C).obj Z'}
    {m' : (forget C).obj Z' ⊗ (forget C).obj Z' ⟶ (forget C).obj Z'}
    (h : IsCentralDualCoend Z i u m) (h' : IsCentralDualCoend Z' i' u' m') :
    ∃! e : Z ≅ Z', ∀ b : C, i b ≫ (forget C).map e.hom = i' b := by
  obtain ⟨e, he, -⟩ := h.isDualCoend.existsUnique_iso h'.isDualCoend
  have hs : ∀ x b, dualCoendSlide i' x b = dualCoendSlide i x b ≫ e.hom ▷ x := fun x b => by
    have : i' = fun b => i b ≫ e.hom := funext fun b => (he b).symm
    simp [dualCoendSlide, this]
  have hc : ∀ x : C, x ◁ e.hom ≫ (halfBraiding Z' x).inv = (halfBraiding Z x).inv ≫ e.hom ▷ x :=
    fun x => DualCoend.whiskerLeft_hom_ext h.isDualCoend x fun b => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, he,
        h'.comp_halfBraiding_inv, hs, ← Category.assoc,
        h.comp_halfBraiding_inv]
  let f : Z ⟶ Z' := homMk e.hom fun x => by
    rw [← Iso.eq_comp_inv, Category.assoc, hc, Iso.hom_inv_id_assoc]
  have : IsIso ((forget C).map f) := inferInstanceAs (IsIso e.hom)
  have : IsIso f := isIso_of_reflects_iso f (forget C)
  refine ⟨asIso f, he, fun e' he' => Iso.ext ((forget C).map_injective ?_)⟩
  exact h.isDualCoend.hom_ext fun b => (he' b).trans (he b).symm

/-- The half-braiding `L ⊗ x ≅ x ⊗ L` in terms of the components: the coevaluation of `x` creates
`x ⊗ x*` on the left, and `i_{x* ⊗ b}` is applied. -/
theorem whiskerRight_comp_halfBraiding_hom (h : IsCentralDualCoend Z i u m) (x b : C) :
    i b ▷ x ≫ (halfBraiding Z x).hom =
      𝟙 _ ⊗≫ η_ x xᘁ ▷ ((b ⊗ (ᘁb : C)) ⊗ x) ⊗≫ x ◁ ((xᘁ ⊗ b) ◁
        (leftDualIso (ExactPairing.tensor (X₁ := (ᘁb : C)) (X₂ := x)) HasLeftDual.exact).hom ≫
          i (xᘁ ⊗ b)) := by
  rw [DualCoend.hom_eq_β h.isDualCoend _ (h.comp_halfBraiding_inv x)]
  exact DualCoend.whiskerRight_comp_β h.isDualCoend x b

/-- The object is free on the unit object, through `u`: every morphism of `C` from `𝟙` to an object
`Y` of the Drinfeld centre is `u` followed by exactly one morphism `Z ⟶ Y` of the centre. -/
theorem bijective_unit_comp (h : IsCentralDualCoend Z i u m) (Y : TensorCat.DrinfeldCenter C) :
    Function.Bijective fun φ : Z ⟶ Y => u ≫ (forget C).map φ := by
  rw [h.unit_eq]
  have key : ∀ {L : C} (β : HalfBraiding L) {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ L}
      (h : IsDualCoend (𝟭 C) L i), (∀ x b : C, x ◁ i b ≫ (β.β x).inv = dualCoendSlide i x b) →
      Function.Bijective fun φ : DrinfeldCenter.mk L β ⟶ Y =>
        coendUnit (𝟭 C) i ≫ (forget C).map φ := by
    intro L β i h hβ
    obtain rfl : β = DualCoend.halfBraiding h := (DualCoend.existsUnique_halfBraiding h).unique hβ
      (DualCoend.whiskerLeft_comp_halfBraiding_inv h)
    exact Published.Links.Coend.isInducedObject h Y
  exact key (Sigma.snd (show Center C from Z)) h.isDualCoend h.comp_halfBraiding_inv

/-- The half-braiding after the unit is the universal coaction of the coend. -/
theorem unit_comp_halfBraiding_hom (h : IsCentralDualCoend Z i u m) (x : C) :
    u ▷ x ≫ (halfBraiding Z x).hom =
      (λ_ x).hom ≫ (universalCoaction (isRightDualCoend_toRightCoendLeg h.isDualCoend)).app x := by
  have hi := h.isDualCoend
  change _ = (λ_ x).hom ≫ (universalCoaction (isRightDualCoend_toRightCoendLeg hi)).app x
  rw [h.unit_eq, DualCoend.hom_eq_β hi _ (h.comp_halfBraiding_inv _)]
  exact Published.Links.Coend.whiskerRight_comp_β hi x

end General

section Example

open groupCohomology

variable {k : Type u} [Field k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1) [Fintype G] [DecidableEq G]

include h1 in
/-- The coend of the vector spaces graded by a finite abelian group: its unit and its multiplication
are those of the group algebra, and there is exactly one half-braiding. -/
theorem existsUnique_isCentralDualCoend_vecG :
    ∃! β : HalfBraiding (VecG.coendObj k (mulAbelianCocycles₃.toCocycle ζ)),
      IsCentralDualCoend (DrinfeldCenter.mk _ β) VecG.coendι (VecG.coendBasis k ζ 1)
        (VecG.coendMul k ζ) := by
  have h : IsDualCoend (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) _ VecG.coendι :=
    VecG.isDualCoend_coendObj
  obtain ⟨β, hβ, hu⟩ := DualCoend.existsUnique_halfBraiding h
  exact ⟨β, ⟨h, (VecG.coendUnit_eq ζ h1).symm, VecG.isDualCoendMul_coendMul ζ h1 h, hβ⟩,
    fun β' h' => hu β' h'.4⟩

/-- If the group is not trivial, the half-braiding of the coend that fixes its basis vectors is not
the canonical one. -/
theorem not_isCentralDualCoend_vecG [Nontrivial G]
    (u : 𝟙_ _ ⟶ VecG.coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (m : _ ⟶ _) :
    ¬ IsCentralDualCoend (DrinfeldCenter.mk (VecG.coendObj k (mulAbelianCocycles₃.toCocycle ζ))
      (VecG.repHalfBraiding 1)) VecG.coendι u m := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  refine comp_repHalfBraiding_one_comp_coendCoord_ne_zero (k := k)
    (ω := mulAbelianCocycles₃.toCocycle ζ) x 1 ?_
  rw [← Category.assoc]
  refine (congrArg (· ≫ coendCoord 1 ▷ VecG.single k (mulAbelianCocycles₃.toCocycle ζ) x)
    (h.comp_halfBraiding_inv (VecG.single k _ x) (VecG.single k _ 1))).trans
      (slide_comp_coendCoord_eq_zero ?_)
  rwa [mul_one]

end Example

section Crossed

open CrossedRel

variable {G : Type} [Group G]

/-- In crossed sets an object `x` passes the component of `b` by the relation between `(u, l, d)`
and `((|w| |d|, c), w)` for `u = c • w` and `l = c • d`. -/
theorem rel_dualCoendSlide (x b : CrossedRel G) (u : x.α) (l d : b.α) (q : CoendPt G × x.α) :
    Hom.rel (dualCoendSlide (fun b => leftCoendι b) x b) ((u, (l, d)) : x.α × (b.α × b.α)) q ↔
      q.1.base = x.deg q.2 * b.deg d ∧ u = q.1.move • q.2 ∧ l = q.1.move • d := by
  simp only [dualCoendSlide, rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_inv,
    rel_associator_hom, rel_rightUnitor_inv, rel_leftCoevaluation, rel_leftDualTensorIso_inv,
    exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, _, _, _, _, ⟨h, rfl⟩, ⟨_, _, _, ⟨h', rfl⟩, h₁, h₂⟩, rfl⟩
    obtain ⟨h'', rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h''.trans h')
    exact ⟨h₁, Prod.mk.inj h₂⟩
  · rintro ⟨h₁, rfl, rfl⟩
    exact ⟨_, _, _, q.2, _, ⟨rfl, rfl⟩, ⟨_, _, _, ⟨rfl, rfl⟩, h₁, rfl⟩, rfl⟩

/-- The coend of crossed sets: `(s₁, c₁)` times `(s₂, c₂)` is `(s₂ s₁, c₁)`, if `c₂ = s₁ c₁ s₁⁻¹`,
and the unit consists of the pairs `(1, c)`. -/
theorem exists_isCentralDualCoend_crossed :
    ∃ u, IsCentralDualCoend (DrinfeldCenter.mk (leftCoend G)
      (Published.Links.Coend.crossedHalfBraiding G)) (fun b => leftCoendι b) u leftCoendMul ∧
        ∀ q : CoendPt G, Hom.rel u PUnit.unit q ↔ q.base = 1 := by
  refine ⟨_, ⟨isDualCoend_leftCoend, rfl,
    (DualCoendMulSanity.isDualCoendMul_crossed_iff leftCoendMul).2.2 fun _ _ _ => Iff.rfl,
      fun x b => ?_⟩, fun q => ?_⟩
  swap
  · change Hom.rel (coendUnit (𝟭 (CrossedRel G)) fun b => leftCoendι b) PUnit.unit q ↔ _
    simp only [coendUnit, Functor.LaxMonoidal.id_ε, Functor.id_map, Category.id_comp, rel_comp,
      rel_leftCoevaluation]
    constructor
    · rintro ⟨⟨a, b⟩, _, h⟩
      exact ((rel_leftCoendι _ a b q).1 h).1
    · exact fun h => ⟨(PUnit.unit, PUnit.unit), ⟨(PUnit.unit, PUnit.unit), rfl, PUnit.unit, rfl,
        rfl⟩, (rel_leftCoendι _ _ _ q).2 ⟨h, rfl⟩⟩
  rw [Iso.comp_inv_eq]
  refine hom_ext fun p q => ?_
  obtain ⟨v, l, d⟩ := p
  constructor
  · rintro ⟨rfl, hb, hm⟩
    refine ⟨(⟨x.deg (q.2.move⁻¹ • q.1) * q.2.base, q.2.move⟩, q.2.move⁻¹ • q.1),
      (rel_dualCoendSlide x b q.1 l d _).2 ⟨congrArg _ hb, (smul_inv_smul _ _).symm, hm⟩, ?_⟩
    exact (Published.Links.Coend.rel_crossedSwapIso x _ _).2 (Prod.ext (smul_inv_smul _ _)
      (CoendPt.ext (inv_mul_cancel_left _ _) rfl))
  · rintro ⟨⟨c, w⟩, hc, rfl⟩
    obtain ⟨hb, hv, hl⟩ := (rel_dualCoendSlide x b v l d _).1 hc
    exact ⟨hv, (congrArg _ hb).trans (inv_mul_cancel_left (x.deg w) (b.deg d)), hl⟩

/-- For a nontrivial group the half-braiding that the coend has from the braiding of crossed sets is
not the canonical one. -/
theorem not_isCentralDualCoend_braiding [Nontrivial G] (u : 𝟙_ _ ⟶ leftCoend G) (m : _ ⟶ _) :
    ¬ IsCentralDualCoend (show TensorCat.DrinfeldCenter (CrossedRel G) from
      Center.ofBraidedObj (leftCoend G)) (fun b => leftCoendι b) u m := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have key : orbit g ◁ leftCoendι (orbit 1) ≫ (β_ (leftCoend G) (orbit g)).inv =
      dualCoendSlide (fun b => leftCoendι b) (orbit g) (orbit 1) := h.comp_halfBraiding_inv _ _
  have h₁ : Hom.rel (dualCoendSlide (fun b => leftCoendι b) (orbit g) (orbit 1))
      ((1, (1, 1)) : G × (G × G)) ((⟨1, 1⟩, 1) : CoendPt G × G) := by
    rw [← key]
    refine ⟨((1, ⟨1, 1⟩) : G × CoendPt G), ⟨rfl, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · rw [rel_braiding_inv]
      simp
  have h₂ := ((rel_dualCoendSlide _ _ _ _ _ _).1 h₁).1
  simp at h₂
  exact hg h₂.symm

end Crossed

end Published3.CentralDualCoendSanity

end
