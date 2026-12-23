/-
Tests of the cohomology of the classifying space of a categorical group.
-/
import Canon.AlgebraicTopology.Cohomology.CentralExtension
import Canon.Lemmas.FurtherTheory.FourthInvariant.SecondCohomology
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Tests of the cohomology of the classifying space of a categorical group

The classifying space is connected, so that its cohomology of degree zero is `A`.  For a group seen
as a discrete categorical group the cohomology is that of the group, in every degree: homomorphisms
in degree one, nothing in positive degrees for the trivial group, and for the group of order two,
whose classifying space is the infinite projective space, one non-zero class with coefficients `ℤ/2`
in each degree.  For the categorical group with one object and automorphisms `B` the classifying
space is `K(B, 2)`, and its second cohomology is the group of homomorphisms from `B`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.CohomologySanity

open CategoryTheory MonoidalCategory groupCohomology

universe v u w t

section General

variable (K : Type u) [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K] (A : Type t)
  [AddCommGroup A]

/-- It is the cohomology of the nerve as a simplicial set. -/
theorem eq_simplicialCohomology (n : ℕ) :
    classifyingCohomology K A n = (classifyingSSet K).simplicialCohomology A n :=
  rfl

variable {K} in
/-- A simplex with edges isomorphic to the unit and triangles the unitors. -/
def ofUnits {ι : Type} [Preorder ι] (V : ι → Σ X : K, X ≅ 𝟙_ K) : Simplex K ι where
  edge i _ _ := (V i).1
  triangle {i j _} _ _ := ((V i).2.hom ⊗ₘ (V j).2.hom) ≫ (λ_ (𝟙_ K)).hom ≫ (V i).2.inv
  triangle_assoc {i j l _} _ _ _ := by
    simp only [← Category.assoc, cancel_mono]
    simp only [Category.assoc]
    have h₁ : (((V i).2.hom ⊗ₘ (V j).2.hom) ≫ (λ_ (𝟙_ K)).hom ≫ (V i).2.inv) ▷ (V l).1 ≫
        ((V i).2.hom ⊗ₘ (V l).2.hom) =
          (((V i).2.hom ⊗ₘ (V j).2.hom) ⊗ₘ (V l).2.hom) ≫ (λ_ (𝟙_ K)).hom ▷ 𝟙_ K := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id]
    have h₂ : (V i).1 ◁ (((V j).2.hom ⊗ₘ (V l).2.hom) ≫ (λ_ (𝟙_ K)).hom ≫ (V j).2.inv) ≫
        ((V i).2.hom ⊗ₘ (V j).2.hom) =
          ((V i).2.hom ⊗ₘ ((V j).2.hom ⊗ₘ (V l).2.hom)) ≫ 𝟙_ K ◁ (λ_ (𝟙_ K)).hom := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id]
    rw [h₁, h₂, ← associator_naturality_assoc, triangle, unitors_equal]
  exists_unit i := ⟨(V i).2, by simp⟩

/-- The simplices of dimension zero are those of the isomorphisms with the unit. -/
theorem exists_ofUnits (x : Simplex K (Fin 1)) : ∃ V, x = ofUnits fun _ => V := by
  obtain ⟨E, T, _, hE⟩ := x
  obtain ⟨X, rfl⟩ : ∃ X : K, E = fun _ _ _ => X := ⟨E 0 0 le_rfl, by
    funext i j _
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rfl⟩
  obtain ⟨U, hU⟩ := hE 0
  refine ⟨⟨X, U⟩, ?_⟩
  unfold ofUnits
  congr
  funext i j l _ _
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  obtain rfl := Subsingleton.elim l 0
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).2 hU

/-- **The classifying space is connected**: its cohomology of degree zero is `A`. -/
theorem nonempty_addEquiv_zero : Nonempty (A ≃+ classifyingCohomology K A 0) := by
  have hA (a : A) : (fun _ => a : Cochain K A 0) ∈ (coboundary K A 0).ker := by
    refine AddMonoidHom.mem_ker.2 (funext fun x => ?_)
    simp [coboundary, Fin.sum_univ_two]
  let f : A →+ (coboundary K A 0).ker :=
    AddMonoidHom.mk' (fun a => ⟨fun _ => a, hA a⟩) fun _ _ => rfl
  refine ⟨AddEquiv.ofBijective (classifyingCohomology.mk.comp f) ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h := AddSubgroup.mem_bot.1 (AddSubgroup.mem_addSubgroupOf.1
      ((QuotientAddGroup.eq_zero_iff _).1 ha))
    exact congrFun h (ofUnits fun _ => ⟨𝟙_ K, Iso.refl _⟩)
  · intro κ
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
    refine ⟨c.1 (ofUnits fun _ => ⟨𝟙_ K, Iso.refl _⟩), congrArg classifyingCohomology.mk
      (Subtype.ext (funext fun x => ?_))⟩
    obtain ⟨V, rfl⟩ := exists_ofUnits K x
    have h := congrFun (AddMonoidHom.mem_ker.1 c.2) (ofUnits ![⟨𝟙_ K, Iso.refl _⟩, V])
    have hδ (i : Fin 2) : (classifyingSSet K).δ i (ofUnits ![⟨𝟙_ K, Iso.refl _⟩, V]) =
        ofUnits fun _ => ![⟨𝟙_ K, Iso.refl _⟩, V] (i.succAbove 0) :=
      congrArg ofUnits (funext fun j : Fin 1 => by rw [Subsingleton.elim j 0]; rfl)
    simp only [coboundary, AddMonoidHom.mk'_apply] at h
    rw [Fin.sum_univ_two, hδ, hδ] at h
    refine (neg_add_eq_zero.1 ?_)
    refine Eq.trans ?_ h
    change -c.1 _ + c.1 _ = (1 : ℤ) • c.1 _ + (-1 : ℤ) • c.1 _
    rw [one_smul, neg_one_smul, add_comm]
    rfl

end General

attribute [local instance] isCategoricalGroup_discrete

variable {A : Type w} [AddCommGroup A] {G : Type (max w t)} [Group G]

variable (A G) in
/-- **The classifying space of a group has the cohomology of the group.** -/
theorem nonempty_addEquiv_groupCohomology (n : ℕ) :
    Nonempty (classifyingCohomology (Discrete G) A n ≃+
      groupCohomology (Rep.trivial (ULift.{max w t} ℤ) G (ULift.{t} A)) n) :=
  ⟨discreteCohomologyEquiv A G n⟩

/-- **The first cohomology of the classifying space of a group** is its group of homomorphisms. -/
theorem nonempty_addEquiv_one (G : Type) [Group G] (A : Type) [AddCommGroup A] :
    Nonempty (classifyingCohomology (Discrete G) A 1 ≃+ (Additive G →+ A)) :=
  ⟨(discreteCohomologyEquiv.{0, 0} A G 1).trans
    ((H1IsoOfIsTrivial (trivialModule.{0, 0} A G)).toLinearEquiv.toAddEquiv.trans
      (AddEquiv.addMonoidHomCongrRight AddEquiv.ulift))⟩

/-- A point has no cohomology in positive degrees. -/
theorem subsingleton_of_trivial (A : Type) [AddCommGroup A] (n : ℕ) :
    Subsingleton (classifyingCohomology (Discrete Unit) A (n + 1)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_groupCohomology.{0, 0} A Unit (n + 1)
  have := ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton
    (Rep.trivial (ULift.{0} ℤ) Unit (ULift.{0} A)) n)
  exact e.toEquiv.subsingleton

section Two

open Rep.FiniteCyclicGroup

/-- The group of order two. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- **The infinite projective space** has two classes with coefficients `ℤ/2` in each degree. -/
theorem card_two (n : ℕ) :
    Nat.card (classifyingCohomology (Discrete Two) (ZMod 2) n) = 2 := by
  let V := trivialModule.{0, 0} (ZMod 2) Two
  let g : Two := Multiplicative.ofAdd 1
  have hg : ∀ x, x ∈ Subgroup.zpowers g := by
    refine fun x => Subgroup.mem_zpowers_iff.2 ⟨(x.toAdd.val : ℤ), ?_⟩
    revert x
    decide
  have hnorm : ModuleCat.ofHom V.norm.hom.toLinearMap = 0 := by
    ext x
    simp [Representation.norm]
    exact (by decide : ∀ y : ZMod 2, 2 * y = 0) x.down
  have hsub : ModuleCat.ofHom (Rep.applyAsHom V g - 𝟙 V).hom.toLinearMap = 0 := by
    ext x
    simp [Rep.sub_hom]
  have hV : Nat.card V = 2 :=
    (Nat.card_congr Equiv.ulift).trans ((Nat.card_eq_fintype_card).trans (ZMod.card 2))
  have key : Nonempty (groupCohomology V n ≅ ModuleCat.of (ULift ℤ) V) := by
    rcases Nat.even_or_odd n with hn | hn
    · rcases Nat.eq_zero_or_pos n with rfl | h
      · exact ⟨H0IsoOfIsTrivial V⟩
      · have : NeZero n := ⟨h.ne'⟩
        exact ⟨groupCohomologyIsoEven V g hg n hn ≪≫
          (ShortComplex.LeftHomologyData.ofZeros _ hnorm hsub).homologyIso⟩
    · exact ⟨groupCohomologyIsoOdd V g hg n hn ≪≫
          (ShortComplex.LeftHomologyData.ofZeros _ hsub hnorm).homologyIso⟩
  obtain ⟨e⟩ := key
  obtain ⟨e'⟩ := nonempty_addEquiv_groupCohomology.{0, 0} (ZMod 2) Two n
  exact ((Nat.card_congr e'.toEquiv).trans (Nat.card_congr e.toLinearEquiv.toEquiv)).trans hV

end Two

/-- **The second cohomology of `K(B, 2)`**, the classifying space of the categorical group with one
object and automorphisms `B`, is the group of homomorphisms from `B`. -/
theorem nonempty_addEquiv_two (B : Type) [CommGroup B] (A : Type) [AddCommGroup A] :
    Nonempty (classifyingCohomology (OneObject B) A 2 ≃+ (Additive B →+ A)) :=
  ⟨secondCohomologyOneObject B A⟩

end FurtherTheory.FourthInvariant.CohomologySanity

end
