import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.Dichromatic.InvariantValue
import Canon.Lemmas.Dichromatic.ModularValues
import Canon.Lemmas.Dichromatic.SplitUnion
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Lemmas.TensorCat.FDRepSphericalDim
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.SemionGaussSum
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.QuantumInvariant.Dichromatic
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.TensorCat.Centralizer.Sanity
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Modular.Sanity
import Canon.TensorCat.ModularTensorCategory.Sanity
import Canon.TensorCat.PivotalFunctor.Sanity
import Canon.YangLee.Category.Sanity
import Canon.Lemmas.TensorCat.PivotalFunctorDim

/-!
# Tests for the dichromatic invariant of a pivotal functor

* Values on small closed braids: the empty link has the evaluation and the value `1`; the unknot
  of framing `0` has the evaluation `dim Ω_D` with a dot and `∑ dim X * dim FX` without.
* For an inclusion of `Rep G` in `Z(Vec_G)`: `dim Ω_C = |G|`, `dim (FΩ_C)' = 1`, the unknot of
  framing `0` has the evaluations `|G|²` and `|G|` and the values `|G|` with a dot, `1` without.
  So the 4-sphere has the invariant `1`, from both of its presentations, and the product of the
  circle and the 3-sphere has `|G|`.
* Colours: the unknot has the dimension of its colour, the evaluation is linear in each component
  and gives back the link labelled by objects; the transparent part is the whole colour in a
  symmetric category and drops a simple object of the double of the group with two elements, and
  for the identity functor `dim (FΩ_C)'` is the transparent dimension of the category.
* For the identity of `Rep G`, in which every object is transparent, `dim Ω_C'` is `|G|` and the
  unknot has the value `1`, dotted or not.
* Crossings and framings: for the identity functor the unknots of framing `±1` have the two
  Gauss sums as evaluations, so for every modular category the projective plane has the invariant
  `p₊ / dim Ω` and its reverse `p₋ / dim Ω`: `(1 ± i) / 2` for the semion, and
  `(1 + φ² e^{4πi/5}) / (1 + φ²)` on the plane for the Fibonacci category; the Hopf link with one
  dot, a cancelling pair of handles, has the value `1` for every modular category and for every
  finite group; the value is multiplicative for split unions.
* Classes: whether a class keeps its coefficient is read on any object of it; of the four lines
  graded by the group with four elements, with the braiding `2 ^ (a * b)` over the field with
  five, the two of even degree keep it.  For the identity functor of a modular category the
  value is `⟨L(Ω, Ω)⟩ / dim Ω ^ h₂`.
* What fails: a manifold that is not compact has no invariant, the closed 4-ball has none,
  though the empty link presents it, the 4-sphere has none for the identity functor of the semion
  category with another pivotal structure on the source, and no manifold has one when
  `dim Ω_D` is zero, or when the twist is not the identity on a transparent object, as for the
  twist `-1` on the odd line of super vector spaces.
* `dim Ω_C` is the category dimension of the simple objects, over an algebraically closed field the
  global dimension of the fusion category and, for the pivotal structure of a ribbon structure, the
  premodular dimension.
-/

namespace Dichromatic

universe w w' v v' u u'

open CategoryTheory hiding SimpleClass

open MonoidalCategory Limits TensorCat ReshetikhinTuraev groupCohomology
  TensorCat.VecG
open scoped Manifold ContDiff

section Colours

variable {k : Type w} [Field k]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}
  {I : Type u} {J : Type w'} [Fintype I] [Fintype J] (V : I ⊕ J → D) (c : I ⊕ J → k)
  [HasBiproduct V]

/-- Value. The unknot of framing `0` without a dot has the dimension of the second colour. -/
theorem colourEvaluation_nil_one_undotted (hθ : IsTwist θ) :
    colourEvaluation k θ V c ([] : List (Fin (1 - 1) × Bool)) ∅ =
      ∑ j, c (.inr j) * ribbonScalarDim k θ (V (.inr j)) := by
  classical
  let _ : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [colourEvaluation, (Equiv.funUnique _ _).symm.sum_comp _ |>.symm, Fintype.sum_sum_type]
  simp only [colouredTrace_nil_one θ V hθ, Fintype.prod_unique]
  simp [ribbonScalarDim]

/-- Value. With a dot it has the dimension of the first colour. -/
theorem colourEvaluation_nil_one_dotted (hθ : IsTwist θ) :
    colourEvaluation k θ V c ([] : List (Fin (1 - 1) × Bool)) Set.univ =
      ∑ i, c (.inl i) * ribbonScalarDim k θ (V (.inl i)) := by
  classical
  let _ : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [colourEvaluation, (Equiv.funUnique _ _).symm.sum_comp _ |>.symm, Fintype.sum_sum_type]
  simp only [colouredTrace_nil_one θ V hθ, Fintype.prod_unique]
  simp [ribbonScalarDim]

/-- Property. The evaluation is linear in each component: multiplying the first colour by `t` and
the second by `s` multiplies it by `t` once for each dotted and `s` once for each other
component. -/
theorem colourEvaluation_scale (t s : k) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (Component w)) :
    colourEvaluation k θ V (fun x => Sum.elim (fun _ => t) (fun _ => s) x * c x) w d =
      t ^ d.ncard * s ^ dᶜ.ncard * colourEvaluation k θ V c w d := by
  classical
  unfold colourEvaluation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs with h
  · rw [Finset.prod_mul_distrib, ← mul_assoc]
    congr 2
    have hx : ∀ x, Sum.elim (fun _ : I => t) (fun _ : J => s) (col x) =
        if x ∈ d then t else s := fun x => by
      rcases hcol : col x with i | j
      · rw [if_pos ((h x).1 (by rw [hcol]; rfl))]; rfl
      · rw [if_neg fun hd => by simpa [hcol] using (h x).2 hd]; rfl
    simp only [hx]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Set.ncard_eq_toFinset_card',
      Set.ncard_eq_toFinset_card']
    congr 3 <;> ext <;> simp
  · rw [mul_zero]

/-- Property. For two colours that are single objects it is the invariant of the link labelled by
the objects. -/
theorem colourEvaluation_single (X Y : D)
    [HasBiproduct (Sum.elim (fun _ : Unit => X) fun _ : Unit => Y)] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) [DecidablePred (· ∈ d)] :
    colourEvaluation k θ (Sum.elim (fun _ : Unit => X) fun _ : Unit => Y) (fun _ => 1) w d =
      endScalar k (braidClosureValue.colouredTrace θ
        (Sum.elim (fun _ : Unit => X) fun _ : Unit => Y) w
          fun x => if x ∈ d then .inl () else .inr ()) := by
  classical
  unfold colourEvaluation
  rw [Finset.sum_eq_single (fun x => if x ∈ d then Sum.inl () else Sum.inr ())]
  · rw [if_pos fun x => by beta_reduce; split_ifs with h <;> simp [h]]; simp
  · intro col _ hne
    refine if_neg fun h => hne (funext fun x => ?_)
    by_cases hx : x ∈ d
    · rcases hcol : col x with ⟨⟩ | ⟨⟩
      · rw [if_pos hx]
      · simpa [hcol] using (h x).2 hx
    · rcases hcol : col x with ⟨⟩ | ⟨⟩
      · exact absurd ((h x).1 (by rw [hcol]; rfl)) hx
      · rw [if_neg hx]
  · simp

end Colours

section Transparent

/-- Property. In a symmetric category a colour is its own transparent colour. -/
theorem transparentPart_of_symmetric {k : Type w} [Field k] {D : Type u'} [Category.{v} D]
    [Preadditive D] [MonoidalCategory D] [SymmetricCategory D] (c : TensorCat.SimpleClass D → k) :
    transparentPart k c = c := by
  funext a
  rw [transparentPart, if_pos (CentralizerSanity.mugerCenter_of_symmetric (D := D) ▸ trivial)]

/-- What fails. In the double of the group with two elements some simple object is not
transparent and loses its coefficient. -/
theorem exists_transparentPart_eq_zero :
    ∃ a : TensorCat.SimpleClass
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))),
      transparentPart ℂ (fun _ => 1) a = 0 := by
  classical
  obtain ⟨X, hs, -, hadd, -, -, hb, -⟩ := exists_toric_modular_data ℂ two_ne_zero
  have := hs (1, 0)
  refine ⟨TensorCat.SimpleClass.mk (X (1, 0)), ?_⟩
  obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso (X (1, 0))
  rw [transparentPart, if_neg]
  intro h
  have h1 := h (X (0, 1)) trivial
  have h2 : (β_ (X (1, 0)) (X (0, 1))).hom ≫ (β_ (X (0, 1)) (X (1, 0))).hom =
      𝟙 (X (1, 0) ⊗ X (0, 1)) := by
    rw [← cancel_epi (e.hom ▷ X (0, 1)), Category.comp_id,
      BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right]
    rw [Centralize] at h1
    rw [← Category.assoc, h1, Category.id_comp]
  rw [hb] at h2
  norm_num [ZMod.val_zero, ZMod.val_one] at h2
  obtain ⟨f⟩ := hadd (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have hne : 𝟙 (X (1, 0) ⊗ X (0, 1)) ≠ 0 := fun h0 => id_nonzero (X ((1, 0) + (0, 1))) (by
    rw [← f.hom_inv_id, ← Category.id_comp f.inv, h0, zero_comp, comp_zero])
  apply hne
  have : (2 : ℂ) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h2]; simp
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

open Classical in
/-- Property. The coefficient does not depend on the chosen representative: it is kept exactly
when some, equivalently every, object of the class is transparent. -/
theorem transparentPart_mk {k : Type w} [Field k] {D : Type u'} [Category.{v} D]
    [Preadditive D] [MonoidalCategory D] [BraidedCategory D] (c : TensorCat.SimpleClass D → k)
    (X : D) [Simple X] :
    transparentPart k c (TensorCat.SimpleClass.mk X) =
      if mugerCenter D X then c (TensorCat.SimpleClass.mk X) else 0 := by
  obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso X
  have h : mugerCenter D (TensorCat.SimpleClass.mk X).out ↔ mugerCenter D X :=
    (mugerCenter D).prop_iff_of_iso e
  rw [transparentPart]
  simp only [h]

/-- The element `2` of order four of the units of the field with five elements. -/
def twoUnit : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The bicharacter `(a, b) ↦ 2 ^ (a * b)` of the group with four elements. -/
def fourCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 5)ˣ :=
  ⟨(1, fun a b => twoUnit ^ (a.toAdd * b.toAdd).val),
    (isAbelianMulCocycle₃_one_left_iff _).2 ⟨by decide, by decide⟩⟩

/-- Value. A category that is not symmetric and has two transparent classes: of the four lines
graded by `ℤ/4` those of degrees `0` and `2` keep their coefficient, the other two lose it. -/
theorem transparentPart_four : ∀ [Fact (Nat.Prime 5)],
    ∀ g : Multiplicative (ZMod 4),
      transparentPart (ZMod 5) (fun _ => (1 : ZMod 5))
          (TensorCat.SimpleClass.mk
            (single (ZMod 5) (mulAbelianCocycles₃.toCocycle fourCocycle) g)) =
        if g.toAdd = 0 ∨ g.toAdd = 2 then 1 else 0 := by
  intro _ g
  classical
  have h : mugerCenter _ (single (ZMod 5) (mulAbelianCocycles₃.toCocycle fourCocycle) g) ↔
      g.toAdd = 0 ∨ g.toAdd = 2 := by
    have hall : ∀ a : Multiplicative (ZMod 4),
        (∀ b, fourCocycle.1.2 a b * fourCocycle.1.2 b a = 1) ↔ a.toAdd = 0 ∨ a.toAdd = 2 := by
      decide
    rw [VecG.mugerCenter_iff, ← hall g]
    exact ⟨fun h b => h PUnit.unit b, fun h _ b => h b⟩
  rw [transparentPart_mk]
  simp only [h]

/-- Property. For the identity functor the transparent dimension is that of the category: the sum
of the squares of the dimensions of the transparent simple objects. -/
theorem transparentDim_id {k : Type w} [Field k] [IsAlgClosed k] {D : Type u'} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    (θ : 𝟭 D ≅ 𝟭 D) (hD : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    transparentDim k θ (𝟭 D) =
      ∑ᶠ a : TensorCat.SimpleClass D, transparentPart k (fun b => ribbonScalarDim k θ b.out) a *
        ribbonScalarDim k θ a.out := by
  classical
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  have := IsLocallyFinite.hasKernels (k := k) (C := D)
  refine finsum_congr fun a => ?_
  have hc : imageKirbyColour k (𝟭 D) a = ribbonScalarDim k θ a.out := by
    rw [imageKirbyColour, finsum_eq_single _ a fun b hb => ?_]
    · have hone : Module.finrank k (a.out ⟶ a.out) = 1 :=
        (LinearEquiv.ofBijective (Algebra.linearMap k (End a.out))
          (IsLocallyFinite.bijective_algebraMap_end k a.out)).finrank_eq.symm.trans
            (Module.finrank_self k)
      rw [Functor.id_obj, hone, Nat.cast_one, mul_one, hD.2.scalarDim_twistPivotal k]
    · have : Subsingleton (a.out ⟶ b.out) :=
        TensorCat.SimpleClass.homOrthogonal_out (C := D) (Ne.symm hb)
      rw [Functor.id_obj, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  simp only [transparentPart, hc]

end Transparent

section General

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}
  [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D)] [HasBiproduct (colour F)]

/-- Value. The empty link has the evaluation `1`. -/
theorem kirbyEvaluation_nil_zero (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ D) ≠ 0)
    (d : Set (Component ([] : List (Fin (0 - 1) × Bool)))) :
    kirbyEvaluation k θ F ([] : List (Fin (0 - 1) × Bool)) d = 1 := by
  have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  unfold kirbyEvaluation colourEvaluation
  rw [Fintype.sum_unique, if_pos fun c => isEmptyElim c, colouredTrace_nil_zero θ _ hθ,
    endScalar_id k h1, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

/-- Value. The empty link has the value `1`, whatever the dimensions. -/
theorem linkInvariant_nil_zero (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ D) ≠ 0)
    (d : Set (Component ([] : List (Fin (0 - 1) × Bool)))) :
    linkInvariant k θ F ([] : List (Fin (0 - 1) × Bool)) d = 1 := by
  have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  rw [linkInvariant, kirbyEvaluation_nil_zero hθ h1, Set.eq_empty_of_isEmpty d,
    Set.eq_empty_of_isEmpty (∅ : Set _)ᶜ]
  simp

/-- Value. The unknot of framing `0` with a dot carries `Ω_D`. -/
theorem kirbyEvaluation_nil_one_dotted (hθ : IsPremodular k θ) :
    kirbyEvaluation k θ F ([] : List (Fin (1 - 1) × Bool)) Set.univ = premodularDim k θ := by
  rw [kirbyEvaluation, colourEvaluation_nil_one_dotted _ _ hθ.2.1,
    ModularSanity.premodularDim_eq_sum k θ hθ]
  simp [colour, weight, sq]

/-- Value. The unknot of framing `0` without a dot carries `FΩ_C`. -/
theorem kirbyEvaluation_nil_one_undotted (hθ : IsTwist θ) :
    kirbyEvaluation k θ F ([] : List (Fin (1 - 1) × Bool)) ∅ =
      ∑ b : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k b.out *
        ribbonScalarDim k θ (F.obj b.out) := by
  rw [kirbyEvaluation, colourEvaluation_nil_one_undotted _ _ hθ]
  simp [colour, weight]

/-- Property. The value is multiplicative for split unions, as the invariant is for connected
sums: the components in `d` and `d'` keep their dots. -/
theorem linkInvariant_split (hθ : IsTwist θ) (hk : Function.Bijective (algebraMap k (End (𝟙_ D))))
    (hC : kirbyDim k C ≠ 0) {a b : ℕ} (w : List (Fin (a - 1) × Bool))
    (w' : List (Fin (b - 1) × Bool)) (d : Set (Component w)) (d' : Set (Component w')) :
    linkInvariant k θ F (splitUnion w w')
        (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d')) =
      linkInvariant k θ F w d * linkInvariant k θ F w' d' :=
  linkInvariant_splitUnion w w' hθ hk hC d d'

end General

section FiniteGroup

/-- The colourings counted for the closure of the empty word: those that are trivial on the
strands without a dot. -/
theorem natCard_colourings_nil (G : Type) [Group G] {n : ℕ} (P : Fin n → Prop) :
    Nat.card {ψ : Fin n → G //
      (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv ([] : List (Fin (n - 1) × Bool))
        (FreeGroup.of j)) = ψ j) ∧
      (∀ j, P j ∨ ψ j = 1) ∧
      ∀ j, FreeGroup.lift ψ (loopWord ([] : List (Fin (n - 1) × Bool)) j) = 1} =
      Nat.card {ψ : Fin n → G // ∀ j, P j ∨ ψ j = 1} := by
  simp [Braid.artinWordEquiv_nil, loopWord, Braid.strandConjugator_nil]

/-- Only the trivial colouring is trivial on the one strand. -/
theorem natCard_trivial_colouring (G : Type) [Group G] :
    Nat.card {ψ : Fin 1 → G // ψ 0 = 1} = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (funext fun i => by
    rw [Subsingleton.elim i 0, a.2, b.2])⟩, ⟨⟨fun _ => 1, rfl⟩⟩⟩

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
  {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

/-- Value. The dimension of the Kirby colour of `Rep G` is `|G|`: six for the symmetries of the
triangle, where the dimensions `1, 1, 2` add up to four. -/
theorem kirbyDim_fdRep_eq (hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    kirbyDim k (FDRep k G) = (Nat.card G : k) :=
  kirbyDim_fdRep hC

/-- Value. The transparent part of `FΩ_C` in the double is the unit, once. -/
theorem transparentDim_inclusion (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    transparentDim k (doubleTwist k G) F = 1 :=
  hF.transparentDim_eq_one

variable [Fintype (TensorCat.SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))]
  [Fintype (TensorCat.SimpleClass (FDRep k G))] [HasBiproduct (colour F)]

/-- Value. The unknot of framing `0` has the evaluations `|G|²` with a dot, `|G|` without. -/
theorem kirbyEvaluation_unknot (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    kirbyEvaluation k (doubleTwist k G) F ([] : List (Fin (1 - 1) × Bool)) Set.univ =
        (Nat.card G : k) ^ 2 ∧
      kirbyEvaluation k (doubleTwist k G) F ([] : List (Fin (1 - 1) × Bool)) ∅ =
        (Nat.card G : k) := by
  classical
  constructor <;>
    rw [hF.kirbyEvaluation_eq, card_component_nil_one, pow_one]
  · rw [natCard_colourings_nil]; simp [Nat.card_fun, sq]
  · rw [natCard_colourings_nil]; simp [natCard_trivial_colouring]

/-- Value. The unknot of framing `0` has the values `|G|` with a dot, as for the product of the
circle and the 3-sphere, and `1` without, as for the 4-sphere. -/
theorem linkInvariant_unknot (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    linkInvariant k (doubleTwist k G) F ([] : List (Fin (1 - 1) × Bool)) Set.univ =
        (Nat.card G : k) ∧
      linkInvariant k (doubleTwist k G) F ([] : List (Fin (1 - 1) × Bool)) ∅ = 1 := by
  constructor <;> rw [hF.linkInvariant_eq]
  · rw [natCard_colourings_nil]; simp [Nat.card_fun]
  · rw [natCard_colourings_nil]; simp [natCard_trivial_colouring]

/-- Value. A dotted unknot and a meridian of framing `0` without a dot, the pair of handles that
cancel, have the value `1` for every finite group, as the 4-sphere. -/
theorem linkInvariant_hopf_cancelling (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    linkInvariant k (doubleTwist k G) F
        [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
        {Component.mk _ 0} = 1 := by
  rw [hF.linkInvariant_eq]
  let w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]
  have hp : Braid.strandPerm w = 1 := by decide
  have h01 : Component.mk w 1 ≠ Component.mk w 0 := by decide
  have hcard : Nat.card {ψ : Fin 2 → G //
      (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
        (∀ j, Component.mk w j ∈ ({Component.mk w 0} : Set _) ∨ ψ j = 1) ∧
        ∀ j, FreeGroup.lift ψ (loopWord w j) = 1} = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨⟨fun _ => 1, ?_⟩⟩⟩
    · suffices h : ∀ a : {ψ : Fin 2 → G //
          (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
            (∀ j, Component.mk w j ∈ ({Component.mk w 0} : Set _) ∨ ψ j = 1) ∧
            ∀ j, FreeGroup.lift ψ (loopWord w j) = 1}, a.1 = fun _ => 1 from
        Subtype.ext ((h a).trans (h b).symm)
      rintro ⟨ψ, -, hd, hl⟩
      have h1 : ψ 1 = 1 := (hd 1).resolve_left h01
      have h0 := hl 1
      rw [show loopWord w 1 = Braid.strandConjugator w 1 by simp [loopWord, hp]] at h0
      unfold w Braid.strandConjugator at h0
      simp [Braid.strandConjugator, Braid.letterConjugator, Braid.artinWordEquiv,
        Braid.artinLetterEquiv, Braid.BraidGroup.adjSwap] at h0
      funext j
      fin_cases j
      · exact h0
      · exact h1
    · have h1 : ∀ g : FreeGroup (Fin 2), FreeGroup.lift (fun _ => (1 : G)) g = 1 := fun g => by
        rw [show FreeGroup.lift (fun _ : Fin 2 => (1 : G)) = 1 from
          FreeGroup.ext_hom _ _ fun _ => by simp]
        rfl
      exact ⟨fun j => h1 _, fun j => Or.inr rfl, fun j => h1 _⟩
  rw [hcard, Nat.cast_one]

end FiniteGroup

section Relation

variable (G : Type) [Group G] [Finite G]
  {F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ))} [F.Monoidal]

/-- Example. The empty link presents the 4-sphere, whose invariant is `1`. -/
theorem isInvariant_sphere (hF : IsUnitDegreeInclusion F) (hC : IsTwist (Iso.refl (𝟭 (FDRep ℂ G))))
    (o : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    letI : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
    IsInvariant ℂ (doubleTwist ℂ G) F (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o 1 := by
  rw [hF.isInvariant_iff]
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun c => c.elim0⟩
  refine ⟨0, [], 0, L, fun c => c.elim0, ∅, Braid.isFramedClosure_nil_zero _ _,
    Kirby.isDottedPresentation_sphere_of_orientation L ∅ o, ?_⟩
  simp

/-- Example. The dotted unknot presents the product of the circle and the 3-sphere, whose
invariant is `|G|`, the number of homomorphisms from `ℤ` to `G`. -/
theorem isInvariant_circle_prod_sphere (hF : IsUnitDegreeInclusion F)
    (hC : IsTwist (Iso.refl (𝟭 (FDRep ℂ G))))
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    letI : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
    IsInvariant ℂ (doubleTwist ℂ G) F
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o (Nat.card G) := by
  rw [hF.isInvariant_iff]
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [linkingMatrix_nil]
    rfl
  have hL := Kirby.isDottedPresentation_greatCircle o
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere] at hL
  refine ⟨1, [], 1, _, _, Set.univ, hcl, hL, ?_⟩
  rw [natCard_colourings_nil]
  simp [Nat.card_fun]

end Relation

section Symmetric

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]

/-- Value. In `Rep G` every object is transparent: for the identity functor the transparent
part is the whole colour, of dimension `|G|`. -/
theorem transparentDim_id_fdRep (hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    transparentDim k (Iso.refl (𝟭 (FDRep k G))) (𝟭 (FDRep k G)) = (Nat.card G : k) := by
  classical
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  refine (transparentDim_id _ (⟨fdRep_isFusion k G, isRibbon_refl_of_symmetric⟩ :
    IsPremodular k (Iso.refl (𝟭 (FDRep k G))))).trans ?_
  rw [transparentPart_of_symmetric, ← fdRep_finsum_sq_finrank k G]
  exact finsum_congr fun b => by rw [fdRep_ribbonScalarDim_refl, sq]

/-- Value. With a symmetric target the unknot has the value `1`, dotted or not. -/
theorem linkInvariant_unknot_id_fdRep (hC : IsTwist (Iso.refl (𝟭 (FDRep k G))))
    [Fintype (TensorCat.SimpleClass (FDRep k G))]
    [HasBiproduct (colour (C := FDRep k G) (𝟭 (FDRep k G)))] :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    linkInvariant k (Iso.refl (𝟭 (FDRep k G))) (𝟭 (FDRep k G))
        ([] : List (Fin (1 - 1) × Bool)) Set.univ = 1 ∧
      linkInvariant k (Iso.refl (𝟭 (FDRep k G))) (𝟭 (FDRep k G))
        ([] : List (Fin (1 - 1) × Bool)) ∅ = 1 := by
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have : NeZero (Nat.card G : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have hG : (Nat.card G : k) ≠ 0 := NeZero.ne _
  have := fdRep_isFusion k G
  have hθ : IsPremodular k (Iso.refl (𝟭 (FDRep k G))) :=
    ⟨this, isRibbon_refl_of_symmetric⟩
  have hN : premodularDim k (Iso.refl (𝟭 (FDRep k G))) = (Nat.card G : k) := by
    rw [ModularSanity.premodularDim_eq_sum k _ hθ, ← fdRep_finsum_sq_finrank k G,
      finsum_eq_sum_of_fintype]
    simp [fdRep_ribbonScalarDim_refl]
  have hd : (Set.univ : Set (Component ([] : List (Fin (1 - 1) × Bool)))).ncard = 1 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_component_nil_one]
  constructor
  · rw [linkInvariant, kirbyEvaluation_nil_one_dotted hθ, hN, transparentDim_id_fdRep,
      kirbyDim_fdRep hC, hd, Set.compl_univ, Set.ncard_empty]
    field_simp
    simp [hG]
  · rw [linkInvariant, kirbyEvaluation_nil_one_undotted hθ.2.1, kirbyDim_fdRep hC,
      Set.compl_empty, hd, Set.ncard_empty]
    simp only [Functor.id_obj, fdRep_scalarDim_twistPivotal_refl, fdRep_ribbonScalarDim_refl]
    simp [← sq, ← finsum_eq_sum_of_fintype, fdRep_finsum_sq_finrank, hG]

end Symmetric

section Triangle

/-- Value. For the symmetries of the triangle `dim Ω_C` is six, not the sum four of the
dimensions `1, 1, 2`. -/
theorem kirbyDim_triangle :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    kirbyDim ℂ (FDRep ℂ (DihedralGroup 3)) = (Nat.card (DihedralGroup 3) : ℂ) :=
  kirbyDim_fdRep isTwist_refl_of_symmetric

/-- Value. For the identity functor of these representations the transparent part has dimension
six. -/
theorem transparentDim_triangle :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    transparentDim ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) (𝟭 (FDRep ℂ (DihedralGroup 3))) =
      (Nat.card (DihedralGroup 3) : ℂ) :=
  transparentDim_id_fdRep isTwist_refl_of_symmetric

/-- Value. Multiplicities count: for the constant functor at two copies of the unit of the
representations of the symmetries of the triangle the transparent part has dimension
`2 * (1 + 1 + 2) = 8`. -/
theorem transparentDim_triangle_double :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    transparentDim ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3))))
        ((Functor.const (FDRep ℂ (DihedralGroup 3))).obj
          (𝟙_ (FDRep ℂ (DihedralGroup 3)) ⊞ 𝟙_ (FDRep ℂ (DihedralGroup 3)))) =
      2 * ∑ᶠ b : TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)),
        ribbonScalarDim ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) b.out := by
  classical
  let _ : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
    twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
  have hP : IsPremodular ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) :=
    ⟨fdRep_isFusion ℂ (DihedralGroup 3), isRibbon_refl_of_symmetric⟩
  have := hP.1
  have := IsLocallyFinite.hasKernels (k := ℂ) (C := FDRep ℂ (DihedralGroup 3))
  set U : TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)) := TensorCat.SimpleClass.unit ℂ _
  obtain ⟨u⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso ℂ (C := FDRep ℂ (DihedralGroup 3))
  have hrk : ∀ a : TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)),
      Module.finrank ℂ (a.out ⟶ 𝟙_ (FDRep ℂ (DihedralGroup 3)) ⊞ 𝟙_ _) =
        if a = U then 2 else 0 := by
    intro a
    have : FiniteDimensional ℂ (a.out ⟶ U.out) := IsLocallyFinite.finite_hom (k := ℂ) _ _
    let e : (a.out ⟶ U.out ⊞ U.out) ≃ₗ[ℂ] (a.out ⟶ U.out) × (a.out ⟶ U.out) :=
      { toFun := fun f => (f ≫ biprod.fst, f ≫ biprod.snd)
        invFun := fun p => biprod.lift p.1 p.2
        map_add' := fun f g => by simp [Preadditive.add_comp]
        map_smul' := fun c f => by simp [Linear.smul_comp]
        left_inv := fun f => biprod.hom_ext _ _ (by simp) (by simp)
        right_inv := fun p => by simp }
    rw [← (Linear.homCongr ℂ (Iso.refl a.out) (biprod.mapIso u u)).finrank_eq, e.finrank_eq,
      Module.finrank_prod,
      TensorCat.SimpleClass.finrank_hom_out ℂ fun X hX f =>
        ((IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f).imp fun c hc => by
          rw [← hc]; rfl]
    split_ifs <;> rfl
  rw [transparentDim, transparentPart_of_symmetric, finsum_eq_single _ U fun a ha => by
    simp [imageKirbyColour, hrk, if_neg ha]]
  simp only [imageKirbyColour, Functor.const_obj_obj, hrk, if_true, Nat.cast_ofNat,
    hP.2.scalarDim_twistPivotal ℂ]
  rw [ribbonScalarDim_unit_out ℂ _ hP.2.1, mul_one, mul_finsum]
  exact finsum_congr fun b => mul_comm _ _

/-- Value. For the constant functor at the unit the dotted unknot still carries `Ω_D`. -/
theorem kirbyEvaluation_triangle : ∀ [Fintype (TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)))]
    [HasBiproduct (colour (C := FDRep ℂ (DihedralGroup 3))
      ((Functor.const (FDRep ℂ (DihedralGroup 3))).obj (𝟙_ (FDRep ℂ (DihedralGroup 3)))))],
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    kirbyEvaluation ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3))))
        ((Functor.const (FDRep ℂ (DihedralGroup 3))).obj (𝟙_ (FDRep ℂ (DihedralGroup 3))))
        ([] : List (Fin (1 - 1) × Bool)) Set.univ =
      premodularDim ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) := by
  intro _ _
  let _ : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
    twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
  exact kirbyEvaluation_nil_one_dotted
    ⟨fdRep_isFusion ℂ (DihedralGroup 3), isRibbon_refl_of_symmetric⟩

/-- Value. For the identity functor the unknot without a dot has the value one. -/
theorem linkInvariant_triangle_undotted :
    ∀ [Fintype (TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)))]
    [HasBiproduct (colour (C := FDRep ℂ (DihedralGroup 3)) (𝟭 (FDRep ℂ (DihedralGroup 3))))],
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    linkInvariant ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) (𝟭 (FDRep ℂ (DihedralGroup 3)))
      ([] : List (Fin (1 - 1) × Bool)) ∅ = 1 := by
  intro _ _
  exact (linkInvariant_unknot_id_fdRep isTwist_refl_of_symmetric).2

/-- Value. For the identity functor the dotted unknot has the value one. -/
theorem linkInvariant_triangle_dotted :
    ∀ [Fintype (TensorCat.SimpleClass (FDRep ℂ (DihedralGroup 3)))]
    [HasBiproduct (colour (C := FDRep ℂ (DihedralGroup 3)) (𝟭 (FDRep ℂ (DihedralGroup 3))))],
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    linkInvariant ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) (𝟭 (FDRep ℂ (DihedralGroup 3)))
      ([] : List (Fin (1 - 1) × Bool)) Set.univ = 1 := by
  intro _ _
  exact (linkInvariant_unknot_id_fdRep isTwist_refl_of_symmetric).1

end Triangle

section Fails

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal]

/-- What fails. The space `ℝ⁴` is not compact: no scalar is its invariant. -/
theorem not_isInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (z : k) :
    ¬ IsInvariant k θ F (EuclideanSpace ℝ (Fin 4)) o z := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, n, w, m, L, e, d, -, hL, -⟩
  have := hL.compactSpace
  have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 4))
  exact not_compactSpace_iff.2 ‹NoncompactSpace _› ‹CompactSpace _›

/-- What fails. Without `dim Ω_D ≠ 0` there is no invariant. -/
theorem not_isInvariant_of_premodularDim_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W)
    (z : k) (h0 : premodularDim k θ = 0) : ¬ IsInvariant k θ F W o z := by
  rintro ⟨-, -, -, -, -, -, -, -, h, -⟩
  exact h h0

/-- What fails. The closed 4-ball is presented by the empty link, but it is not closed: it has no
invariant. -/
theorem not_isInvariant_closedBall
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (z : k) :
    Kirby.IsDottedPresentation L ∅ (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) ∧
      ¬ IsInvariant k θ F (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) z := by
  refine ⟨Kirby.isDottedPresentation_closedBall L ∅, ?_⟩
  rintro ⟨-, -, -, -, -, -, -, -, -, -, hb, -⟩
  rw [Manifold.ClosedBall.boundary_eq] at hb
  have hp : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have h1 : (⟨_, hp⟩ : Manifold.ClosedBall 4) ∈ {x : Manifold.ClosedBall 4 | ‖x.val‖ = 1} := by
    change ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1
    simp
  rw [hb] at h1
  exact h1

/-- What fails. So `ℝ⁴` has no invariant for the identity functor of the representations of
the symmetries of the triangle. -/
theorem not_isInvariant_triangle_euclideanSpace :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    ∀ z : ℂ, ¬ IsInvariant ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3))))
      (𝟭 (FDRep ℂ (DihedralGroup 3))) (EuclideanSpace ℝ (Fin 4))
      (Manifold.Orientation.euclidean 4) z := by
  let _ : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
    twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
  exact not_isInvariant_euclideanSpace _

/-- What fails. So the closed 4-ball has no invariant for that functor. -/
theorem not_isInvariant_triangle_closedBall :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
        twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
    ∀ z : ℂ, ¬ IsInvariant ℂ (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3))))
      (𝟭 (FDRep ℂ (DihedralGroup 3))) (Manifold.ClosedBall 4)
      (Manifold.ClosedBall.orientation 4) z := by
  let _ : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
    twistPivotal (Iso.refl _) isTwist_refl_of_symmetric
  exact fun z => (not_isInvariant_closedBall
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun c => c.elim0⟩ z).2

end Fails

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} [Fintype (TensorCat.SimpleClass D)]
  [HasBiproduct (colour (C := D) (𝟭 D))]

/-- Value. For the identity functor the unknots of framing `1` and `-1` without a dot have the
evaluations `∑ θ_a (dim a)²` and `∑ θ_a⁻¹ (dim a)²`, the two Gauss sums: the positive letter is
the positive crossing. -/
theorem kirbyEvaluation_id_kink (hθ : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hθ.2.1
    kirbyEvaluation k θ (𝟭 D) [((0 : Fin (2 - 1)), true)] ∅ = gaussSum k θ 1 ∧
      kirbyEvaluation k θ (𝟭 D) [((0 : Fin (2 - 1)), false)] ∅ = gaussSum k θ (-1) := by
  let _ : PivotalCategoryB D := twistPivotal θ hθ.2.1
  have := hθ.1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hV := fun a : TensorCat.SimpleClass D => IsLocallyFinite.bijective_algebraMap_end k a.out
  rw [kirbyEvaluation_pos_kink_undotted hθ.2.1, kirbyEvaluation_neg_kink_undotted hθ.2,
    hθ.gaussSum_eq_sum, hθ.gaussSum_eq_sum]
  simp only [Functor.id_obj, hθ.2.scalarDim_twistPivotal k]
  constructor
  · rw [← kirbySum_pos_kink_trace θ (fun a : TensorCat.SimpleClass D => a.out) k hθ.2.1,
      kirbySum_pos_kink θ _ k hθ.2.1 hθ.1.unit_end hV]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
    ring
  · rw [← kirbySum_neg_kink_trace θ (fun a : TensorCat.SimpleClass D => a.out) k hθ.2,
      kirbySum_neg_kink θ _ k hθ.2 hθ.1.unit_end hV]
    exact Finset.sum_congr rfl fun a _ => by simp

/-- Value. For the identity functor of a modular category the Hopf link of framings `0` with one
component dotted, a cancelling pair of handles, has the value `1`. -/
theorem linkInvariant_id_hopf (h : IsModular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
      {Component.mk _ 0} = 1 :=
  linkInvariant_hopf_id h

/-- Property. For the identity functor of a modular category only the components without a dot
are normalised: the value is `⟨L(Ω, Ω)⟩ / dim Ω ^ h₂`. -/
theorem linkInvariant_id (h : IsModular k θ) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (Component w)) :
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    linkInvariant k θ (𝟭 D) w d =
      kirbyEvaluation k θ (𝟭 D) w d / premodularDim k θ ^ dᶜ.ncard := by
  have := h.1.1
  have hN := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1 fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X).1 h).1
  rw [linkInvariant, transparentDim_id_of_isModular h, kirbyDim_twistPivotal h.1, mul_one,
    ← zpow_natCast (premodularDim k θ) d.ncard, ← zpow_add₀ hN, sub_add_cancel, zpow_natCast]

/-- Value. The unknot of framing `1` without a dot has the value `p₊ / dim Ω`, and that of
framing `-1` the value `p₋ / dim Ω`. -/
theorem linkInvariant_id_kink (h : IsModular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), true)] ∅ =
        gaussSum k θ 1 / premodularDim k θ ∧
      linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), false)] ∅ =
        gaussSum k θ (-1) / premodularDim k θ := by
  rw [h.1.gaussSum_eq, h.1.gaussSum_eq]
  exact ⟨linkInvariant_pos_kink_id h.1, linkInvariant_neg_kink_id h.1⟩

end Modular

section ProjectivePlane

variable {k : Type w} [Field k] [IsAlgClosed k]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- Example. For the identity functor of a modular category the projective plane has the invariant
`p₊ / dim Ω`, and with the other orientation `p₋ / dim Ω`, for the Gauss sums
`p₊ = ∑ θ_a (dim a)²` and `p₋ = ∑ θ_a⁻¹ (dim a)²`. -/
theorem isInvariant_id_projectivePlane (h : IsModular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ h.1.2.1
    IsInvariant k θ (𝟭 D) Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation
        (gaussSum k θ 1 / premodularDim k θ) ∧
      IsInvariant k θ (𝟭 D) Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation)
        (gaussSum k θ (-1) / premodularDim k θ) := by
  let _ : PivotalCategoryB D := twistPivotal θ h.1.2.1
  have hp := h.1
  have := hp.1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := D)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (TensorCat.SimpleClass D) := Fintype.ofFinite _
  have hS : ∀ X : D, Simple X → IsSimpleObject k X := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hN, hZ⟩ := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hp hS).1 h
  have hY : ∀ Y : D, mugerCenter D Y → θ.hom.app Y = 𝟙 Y := fun Y hY => by
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hZ Y hY
    have hpt : θ.hom.app b.pt = 𝟙 b.pt := hb.isColimit.hom_ext fun i => by
      simpa [hp.2.1.app_unit] using θ.hom.naturality (b.ι i.as)
    have hn := θ.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map, hpt, Category.comp_id] at hn
    exact (cancel_mono e.hom).1 (hn.symm.trans (Category.id_comp e.hom).symm)
  have key : ∀ (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) (b : Bool)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (e : Fin 1 → Component [((0 : Fin (2 - 1)), b)]),
      Braid.IsFramedClosure [((0 : Fin (2 - 1)), b)] L e →
      Kirby.IsDottedPresentation L ∅ Kirby.ProjectivePlane o →
      IsInvariant k θ (𝟭 D) Kirby.ProjectivePlane o
        (linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), b)] ∅) := fun o b L e he hP =>
    ⟨{ hp.1, isSpherical_twistPivotal hp.2 with }, inferInstance, inferInstance,
      ⟨hp, PivotalFunctorSanity.isPivotalFunctor_id⟩, hY, hS, hS, kirbyDim_twistPivotal hp ▸ hN, hN,
      (transparentDim_id_of_isModular h).symm ▸ one_ne_zero,
      ModelWithCorners.Boundaryless.boundary_eq_empty, 2, _, 1, L, e, ∅, he, hP, inferInstance,
      inferInstance, inferInstance, by rw [Set.image_empty]⟩
  rw [← (linkInvariant_id_kink h).1, ← (linkInvariant_id_kink h).2]
  exact ⟨key _ true _ _ Braid.isFramedClosure_pos_kink Kirby.isDottedPresentation_projectivePlane,
    key _ false _ _ Braid.isFramedClosure_neg_kink Kirby.isDottedPresentation_projectivePlane_neg⟩

end ProjectivePlane

section Semion

/-- Value. In the semion category only the unit is transparent: for the identity functor the
transparent part has dimension one, although `dim Ω` is two. -/
theorem transparentDim_semion :
    letI : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
      twistPivotal (twist VecG.semion) (isRibbon_twist VecG.semion).1
    transparentDim ℂ (twist VecG.semion)
      (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))) = 1 :=
  transparentDim_id_of_isModular VecG.isModular_semion

/-- Value. In the semion category, of twists `1` and `i`, the evaluation of the unknot is
`1 + i` with framing `1` and `1 - i` with framing `-1`. -/
theorem kirbyEvaluation_semion_kink : ∀ [Fintype VecG.SemionClass]
    [HasBiproduct (colour (C := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) (𝟭 _))],
    letI : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
      twistPivotal (twist VecG.semion) (isRibbon_twist VecG.semion).1
    kirbyEvaluation ℂ (twist VecG.semion) (𝟭 _) [((0 : Fin (2 - 1)), true)] ∅ = 1 + Complex.I ∧
      kirbyEvaluation ℂ (twist VecG.semion) (𝟭 _) [((0 : Fin (2 - 1)), false)] ∅ =
        1 - Complex.I := by
  intro _ _
  have hp := VecG.isModular_semion.1
  have h := kirbyEvaluation_id_kink (k := ℂ) hp
  rw [hp.gaussSum_eq, hp.gaussSum_eq, VecG.gaussSumAux_semion, VecG.gaussSumAux_semion] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩ <;> simp [Complex.inv_I, sub_eq_add_neg]

/-- Value. The dichromatic invariant of the identity functor of the semion category sees the
orientation: `(1 + i) / 2` on the projective plane, `(1 - i) / 2` on its reverse. -/
theorem isInvariant_semion_projectivePlane :
    letI : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
      twistPivotal (twist VecG.semion) (isRibbon_twist VecG.semion).1
    IsInvariant ℂ (twist VecG.semion) (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
        Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation ((1 + Complex.I) / 2) ∧
      IsInvariant ℂ (twist VecG.semion) (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
        Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation) ((1 - Complex.I) / 2) := by
  have hN : premodularDim ℂ (twist VecG.semion) = 2 := by
    rw [premodularDim_twist, Nat.card_eq_fintype_card]
    simp
  have h := isInvariant_id_projectivePlane (k := ℂ) VecG.isModular_semion
  rw [VecG.isModular_semion.1.gaussSum_eq, VecG.isModular_semion.1.gaussSum_eq,
    VecG.gaussSumAux_semion, VecG.gaussSumAux_semion, hN] at h
  simpa only [Units.val_one, zpow_one, Units.val_neg, zpow_neg, Complex.inv_I,
    ← sub_eq_add_neg] using h

/-- What fails. The non-trivial character of the group with two elements changes the pivotal
structure of the semion category: the odd line gets the dimension `-1`.  With this structure on the
source alone the identity functor is not pivotal, and the 4-sphere has no invariant for it. -/
theorem not_isInvariant_semion_character {χ : Multiplicative (ZMod 2) →* ℂˣ}
    (hχ : ∀ g, χ g ^ 2 = 1) (h1 : χ ≠ 1)
    (o : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) (z : ℂ) :
    letI : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
      twistPivotal _ (isRibbon_twist_trans_charAut VecG.semion χ hχ).1
    ¬ IsInvariant ℂ (twist VecG.semion) (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o z := by
  let P : PivotalCategoryB (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) :=
    twistPivotal _ (isRibbon_twist_trans_charAut VecG.semion χ hχ).1
  rintro ⟨-, -, -, ⟨hp, hF⟩, -⟩
  refine h1 (MonoidHom.ext fun g => Units.ext ?_)
  have hu : Function.Bijective (algebraMap ℂ
      (End (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))))) := hp.1.unit_end
  have h := @IsPivotalFunctor.scalarDim_obj _ _ _ _ P _ _ _ _ (twistPivotal _ hp.2.1) _ _ ℂ _ _ _ _ _
    _ _ hF hu (id_ne_zero_of_bijective_algebraMap hu)
    (single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g)
  rw [(isRibbon_twist_trans_charAut VecG.semion χ hχ).scalarDim_twistPivotal ℂ] at h
  refine (endScalar_ribbonDim_twist_trans_charAut_single VecG.semion χ g).symm.trans (h.symm.trans ?_)
  exact (hp.2.scalarDim_twistPivotal ℂ _).trans (ribbonScalarDim_twist_single VecG.semion g)

end Semion

section Fibonacci

open YangLee YangLee.FibonacciConjugate

/-- Example. For the Fibonacci category, of dimension `1 + φ²`, the projective plane has the
invariant `(1 + φ² e^{4πi/5}) / (1 + φ²)`, with the golden ratio `φ`. -/
theorem isInvariant_fibonacci_projectivePlane :
    letI : PivotalCategoryB (FibonacciConjugate (RingHom.id ℂ)).Obj :=
      twistPivotal (twist (RingHom.id ℂ)) (CategorySanity.isTwist_twist _)
    IsInvariant ℂ (twist (RingHom.id ℂ)) (𝟭 (FibonacciConjugate (RingHom.id ℂ)).Obj)
      Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation
      ((1 + (Real.goldenRatio : ℂ) ^ 2 * Complex.exp (4 * Real.pi * Complex.I / 5)) /
        (1 + (Real.goldenRatio : ℂ) ^ 2)) := by
  have h : IsModular ℂ (twist (RingHom.id ℂ)) :=
    (ModularTensorCategorySanity.isModularTensorCategory_iff_isModular ℂ _).1
      (CategorySanity.isModularTensorCategory_twist (RingHom.id ℂ))
  obtain ⟨-, -, hinj, hsurj, -⟩ := CategorySanity.hasFusionRules_label (RingHom.id ℂ)
  have hd : ribbonScalarDim ℂ (twist (RingHom.id ℂ)) (label (RingHom.id ℂ) 0) = 1 :=
    ModularSanity.ribbonScalarDim_unit ℂ _ (id_ne_zero_of_bijective_algebraMap (k := ℂ)
      IsTensor.unit_end) h.1.2.1.app_unit
  have hG : gaussSum ℂ (twist (RingHom.id ℂ)) 1 =
      1 + (Real.goldenRatio : ℂ) ^ 2 * Complex.exp (4 * Real.pi * Complex.I / 5) := by
    rw [h.1.gaussSum_eq, gaussSumAux_eq_sum_of_complete ℂ (label (RingHom.id ℂ)) hinj hsurj,
      Fin.sum_univ_two, hd, CategorySanity.ribbonScalarDim_tau_id,
      CategorySanity.twistScalar_label, CategorySanity.twistScalar_tau_id]
    simp [mul_comm]
  have hN : premodularDim ℂ (twist (RingHom.id ℂ)) = 1 + (Real.goldenRatio : ℂ) ^ 2 := by
    rw [h.1.premodularDim_eq, premodularDimAux_eq_sum_of_complete ℂ (label (RingHom.id ℂ)) hinj
      hsurj, Fin.sum_univ_two, hd, CategorySanity.ribbonScalarDim_tau_id, one_pow]
  exact hG ▸ hN ▸ (isInvariant_id_projectivePlane h).1

end Fibonacci

section Comparison

/-- Comparison. The dimension of the Kirby colour is the category dimension of the family of
representatives of the simple objects. -/
theorem kirbyDim_eq_categoryDim (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] :
    kirbyDim k C = PivotalCategoryB.categoryDim k (fun a : TensorCat.SimpleClass C => a.out) :=
  rfl

/-- Comparison. Over an algebraically closed field it is the global dimension of the spherical
fusion category. -/
theorem kirbyDim_eq_globalDim (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] : kirbyDim k C = globalDim k C :=
  (globalDim_eq_categoryDim k).symm

/-- Comparison. For the pivotal structure of a ribbon structure it is the premodular
dimension. -/
theorem kirbyDim_eq_premodularDim (k : Type w) [Field k] {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    (θ : 𝟭 D ≅ 𝟭 D) (hD : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    kirbyDim k D = premodularDim k θ := by
  rw [premodularDim, if_pos hD, premodularDimAux, kirbyDim]
  exact finsum_congr fun a => by rw [hD.2.scalarDim_twistPivotal k]

/-- What fails. The twist of super vector spaces is `-1` on the odd line, which is transparent:
it gives no invariant, for any functor and manifold. -/
theorem not_isInvariant_fermionTwist {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    (F : C ⥤ TensorCat.VecG ℂ
      (mulAbelianCocycles₃.toCocycle (TensorCat.VecG.sVecCocycle ℂ))) [F.Monoidal]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] (o : Manifold.Orientation I W) (z : ℂ) :
    ¬ IsInvariant ℂ (TensorCat.VecG.twist (TensorCat.VecG.sVecCocycle ℂ)) F W o z := by
  rintro ⟨-, -, -, -, h, -⟩
  let s₀ := mulAbelianCocycles₃.toCocycle (TensorCat.VecG.sVecCocycle ℂ)
  let X : TensorCat.VecG ℂ s₀ := VecG.single ℂ s₀ (Multiplicative.ofAdd (1 : ZMod 2))
  have h1 := h X (by rw [VecG.mugerCenter_sVec]; trivial)
  rw [VecG.twist_hom_app_single, VecG.sVecCocycle_braid, toAdd_ofAdd, mul_one,
    VecG.zsign_one] at h1
  have hne := id_nonzero X
  rw [← sub_eq_zero, ← one_smul ℂ (𝟙 X), smul_smul, ← sub_smul, smul_eq_zero] at h1
  exact h1.elim (by norm_num) hne

end Comparison

end Dichromatic
