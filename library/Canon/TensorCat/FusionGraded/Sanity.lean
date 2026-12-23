import Canon.TensorCat.FusionGraded
import Canon.Lemmas.FurtherTheory.GFusion.LineGrading
import Canon.Lemmas.FurtherTheory.GFusion.SimpleSet
import Canon.Lemmas.FurtherTheory.GFusion.TwistedScalars
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `G`-fusion categories

* Over any non-zero commutative ring, such as the integers, the category of the lines labelled by a
  group `A`, finite or not, graded along a homomorphism `A → G`, is a `G`-fusion category exactly
  when the fibres of the homomorphism are finite and not empty; over a field the same holds for the
  graded vector spaces `Vec_A^ω`.  The category of lines has no direct sums, so that it is not an
  additive `G`-fusion category.
* Non-examples: the lines over `ℤ/2` are no `G`-fusion category over the integers, and graded vector
  spaces on which the scalars act through automorphisms of the field that depend on the degree are
  none over the field.
* The source's notion is recovered from its axioms.
* Every simple object is isomorphic to exactly one member of a representative set, the modules of
  morphisms are free of finite rank, the endomorphisms of the unit object are the scalars, and the
  dual of an object of degree `g` has degree `g⁻¹`.
-/

namespace FurtherTheory.FusionGradedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG

universe w w' v u

section Lines

variable (R : Type w) [CommRing R] [Nontrivial R] {G : Type w'} [Group G] {A : Type u} [Group A]

/-- **Lines.**  Over any non-zero commutative ring the lines labelled by a group, finite or not,
graded along a homomorphism, are a `G`-fusion category exactly when the fibres are finite and not
empty, whatever the pivotal structure. -/
theorem isFusionGraded_lineGrading_iff (χ : A →* Rˣ) (d : A →* G) :
    (letI := PointedSkel.charPivotal χ; IsFusionGraded R (lineGrading R d)) ↔
      ∀ g, {a | d a = g}.Finite ∧ {a | d a = g}.Nonempty := by
  let _ := PointedSkel.charPivotal χ
  constructor
  · rintro ⟨-, I, -, hfin, -, -, hdec⟩ g
    refine ⟨((hfin g).1.image PointedSkel.as).subset ?_, ?_⟩
    · rintro a (rfl : d a = g)
      obtain ⟨m, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec ⟨a⟩
      obtain ⟨i, hi⟩ := PointedSkel.exists_as_eq_of_isBilimit b hb
      have ha : (Y i).as = a := hi.trans (PointedSkel.as_eq_of_iso e).symm
      exact ⟨Y i, ⟨hY i, congrArg d ha⟩, ha⟩
    · obtain ⟨X, -, hX⟩ := (hfin g).2
      exact ⟨X.as, hX⟩
  · intro h
    refine ⟨inferInstance, Set.univ, fun X _ => ⟨⟨_, rfl⟩, bijective_algebraMap_line R X⟩,
      fun g => ⟨((h g).1.image fun a => (⟨a⟩ : PointedSkel R A)).subset ?_, ?_⟩, trivial,
      fun X _ Y _ hXY f => PointedSkel.hom_ext (PointedSkel.val_eq_zero f fun e => hXY ?_),
      fun X => ⟨1, fun _ => X, (limitBiconeOfUnique _).bicone, fun _ => trivial,
        ⟨(limitBiconeOfUnique _).isBilimit⟩, ⟨Iso.refl _⟩⟩⟩
    · exact fun X hX => ⟨X.as, hX.2, rfl⟩
    · obtain ⟨a, ha⟩ := (h g).2
      exact ⟨⟨a⟩, trivial, ha⟩
    · cases X
      cases Y
      exact congrArg _ e

/-- The lines of a group, graded by their labels, are a `G`-fusion category: each is the only
simple object of its degree.  The group may be infinite, and the lines have no direct sums. -/
theorem isFusionGraded_lineGrading (χ : G →* Rˣ) :
    letI := PointedSkel.charPivotal χ
    IsFusionGraded R (lineGrading R (MonoidHom.id G)) :=
  (isFusionGraded_lineGrading_iff R χ _).2 fun g => ⟨Set.finite_singleton g, g, rfl⟩

/-- **The integers.**  The lines of a group over the integers are a `G`-fusion category over the
integers, those over `ℤ/2` are not: their endomorphisms are no free module over the integers. -/
theorem isFusionGraded_int_and_not :
    (letI := PointedSkel.charPivotal (1 : G →* ℤˣ);
      IsFusionGraded ℤ (lineGrading ℤ (MonoidHom.id G))) ∧
    ¬ (letI := PointedSkel.charPivotal (1 : G →* (ZMod 2)ˣ);
      IsFusionGraded ℤ (lineGrading (ZMod 2) (MonoidHom.id G))) := by
  refine ⟨isFusionGraded_lineGrading ℤ 1, ?_⟩
  rintro ⟨-, I, hI, -, hunit, -⟩
  refine two_ne_zero ((hI _ hunit).2.1 (a₁ := 2) ?_)
  rw [Algebra.algebraMap_eq_smul_one, two_zsmul, map_zero]
  exact PointedSkel.hom_ext (show (1 + 1 : ZMod 2) = 0 from rfl)

end Lines

section VectorSpaces

variable {k : Type w} [Field k] {G : Type u} [Group G] {A : Type v} [Group A]

/-- **Graded vector spaces.**  `Vec_A^ω`, graded along a homomorphism, is a `G`-fusion category
exactly when the fibres are finite and not empty.  The group `A` may be infinite. -/
theorem isFusionGraded_gradingOfHom_iff {ω : groupCohomology.mulCocycles₃ A kˣ} (φ : A →* G) :
    IsFusionGraded k (gradingOfHom (k := k) (ω := ω) φ) ↔
      ∀ g, {a | φ a = g}.Finite ∧ {a | φ a = g}.Nonempty := by
  constructor
  · intro h g
    obtain ⟨n, I, hI⟩ := h.exists_representativeSet
    obtain ⟨e, -⟩ := exists_equiv_fibre φ g (hI.isRepresentativeSimples g)
    exact ⟨Finite.of_equiv _ e, _, (e ⟨0, hI.nonempty g⟩).2⟩
  · intro h
    have : ∀ g, Finite {a : A // φ a = g} := fun g => (h g).1
    exact isFusionGraded_of_isRepresentativeSet (VecG.instMonoidalLinear k ω)
      (n := fun g => Nat.card {a : A // φ a = g})
      (I := fun g i => single k ω ((Finite.equivFin {a : A // φ a = g}).symm i).1)
      (Grading.isRepresentativeSet_of_components
        (fun g => (h g).2.elim fun a ha => Fin.pos (Finite.equivFin {a : A // φ a = g} ⟨a, ha⟩))
        ⟨Finite.equivFin _ ⟨1, map_one φ⟩, by rw [Equiv.symm_apply_apply]; rfl⟩
        (fun g i _ => ((Finite.equivFin {a : A // φ a = g}).symm i).2)
        (fun g => (fibre_component φ g _).1) (fun g => (fibre_component φ g _).2.1)
        (fun g => (fibre_component φ g _).2.2))

/-- The lines of a group over a field, which have no direct sums, are a `G`-fusion category but no
additive one. -/
theorem not_isGFusion_lineGrading (χ : G →* kˣ) :
    letI := PointedSkel.charPivotal χ
    IsFusionGraded k (lineGrading k (MonoidHom.id G)) ∧
      ¬ (lineGrading k (MonoidHom.id G)).IsGFusion k := by
  let _ := PointedSkel.charPivotal χ
  refine ⟨isFusionGraded_lineGrading k χ, fun h => ?_⟩
  have := h.hasFiniteBiproducts
  have := hasZeroObject_of_hasFiniteBiproducts (PointedSkel k G)
  exact PointedSkel.not_isZero _ (isZero_zero (PointedSkel k G))

/-- **The tensor product has to be bilinear.**  Over a field with an automorphism there is a linear
structure on graded vector spaces, other than the usual one, for which the lines still have scalar
endomorphisms but the category is no `G`-fusion category: the scalars act on the parts of two
degrees through different automorphisms. -/
theorem exists_linear_not_isFusionGraded {ω : groupCohomology.mulCocycles₃ G kˣ}
    (σ : G → k ≃+* k) {g g' : G} (hσ : σ g ≠ σ g') :
    ∃ _ : Linear k (VecG k ω), (∀ h, Function.Bijective (algebraMap k (End (single k ω h)))) ∧
      ¬ IsFusionGraded k (gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)) := by
  let L := twistedLinear (ω := ω) σ
  exact ⟨L, bijective_algebraMap_twistedLinear σ, fun h =>
    hσ (eq_of_monoidalLinear_twistedLinear σ h.linear g g')⟩

end VectorSpaces

section General

variable {k : Type w} [CommRing k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C}

/-- **The source's notion is recovered.**  In a pivotal category over a non-zero commutative ring
with a bilinear tensor product, classes of homogeneous objects with its axioms and a set `I` with
its four conditions extend to a grading which makes the category a `G`-fusion category, and in which
the members of `I` keep their degrees. -/
theorem exists_isFusionGraded_of_simples [Nontrivial k] [MonoidalPreadditive C]
    [MonoidalLinear k C] (P : G → ObjectProperty C)
    (hzero : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    {I : Set C} (hmem : ∀ X ∈ I, ∃ g, P g X)
    (hend : ∀ X ∈ I, Function.Bijective (algebraMap k (End X)))
    (hfin : ∀ g, {X ∈ I | P g X}.Finite ∧ {X ∈ I | P g X}.Nonempty) (hunit : 𝟙_ C ∈ I)
    (horth : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (m : ℕ) (Y : Fin m → C) (b : Bicone Y),
      (∀ a, Y a ∈ I) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ γ : Grading G C, IsFusionGraded k γ ∧ (∀ g X, P g X → γ.component g X) ∧
      ∀ X ∈ I, ∀ g, γ.component g X → P g X := by
  obtain ⟨γ, hP, hI⟩ := SimpleSet.exists_grading hend hdec P hzero htensor hmem
  have h : ∀ g, {X ∈ I | γ.component g X} = {X ∈ I | P g X} := fun g =>
    Set.ext fun X => and_congr_right fun hX => ⟨hI X hX g, hP g X⟩
  exact ⟨γ, ⟨‹MonoidalLinear k C›, I, fun X hX => ⟨(hmem X hX).imp fun g => hP g X, hend X hX⟩,
    fun g => (h g).symm ▸ hfin g, hunit, horth, hdec⟩, hP, hI⟩

/-- **Simple objects.**  Every object whose endomorphisms are the scalars is isomorphic to exactly
one member of some set of homogeneous objects, finitely many of each degree. -/
theorem exists_simples [Nontrivial k] (h : IsFusionGraded k γ) :
    ∃ I : Set C, (∀ g, {X ∈ I | γ.component g X}.Finite) ∧ (∀ X ∈ I, ∃ g, γ.component g X) ∧
      ∀ X : C, Function.Bijective (algebraMap k (End X)) → ∃! Y, Y ∈ I ∧ Nonempty (Y ≅ X) := by
  obtain ⟨I, hI, hfin, -, hzero, hdec⟩ := h.exists_simples
  exact ⟨I, fun g => (hfin g).1, fun X hX => (hI X hX).1, fun X =>
    SimpleSet.existsUnique_iso (fun X hX => (hI X hX).2) hzero hdec⟩

/-- **Morphisms.**  The modules of morphisms of a `G`-fusion category are free of finite rank, as
the source says. -/
theorem free_hom (h : IsFusionGraded k γ) (X Y : C) :
    Module.Free k (X ⟶ Y) ∧ Module.Finite k (X ⟶ Y) := by
  obtain ⟨I, hI, -, -, hzero, hdec⟩ := h.exists_simples
  exact SimpleSet.free_hom (fun X hX => (hI X hX).2) hzero hdec X Y

/-- The endomorphisms of the unit object of a `G`-fusion category are the scalars. -/
theorem unit_end (h : IsFusionGraded k γ) : Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  obtain ⟨I, hI, -, hunit, -⟩ := h.exists_simples
  exact (hI _ hunit).2

/-- Every degree of a `G`-fusion category over a non-zero ring has an object that is not zero. -/
theorem isFaithful [Nontrivial k] (h : IsFusionGraded k γ) : γ.IsFaithful := fun g => by
  obtain ⟨I, hI, hfin, -⟩ := h.exists_simples
  obtain ⟨X, hX, hg⟩ := (hfin g).2
  exact ⟨X, hg, fun hz => SimpleSet.id_ne_zero (hI X hX).2 (hz.eq_of_src _ _)⟩

/-- The dual of an object of degree `g` has degree `g⁻¹`, as the source asks. -/
theorem rightDual_mem (_h : IsFusionGraded k γ) {g : G} {X : C} (hX : γ.component g X) :
    γ.component g⁻¹ Xᘁ := by
  have := γ.monoidalPreadditive
  exact γ.of_exactPairing_right X Xᘁ hX

end General

end FurtherTheory.FusionGradedSanity
