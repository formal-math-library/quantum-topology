import Canon.TensorCat.GFusion
import Canon.TensorCat.FusionGraded
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.FurtherTheory.GFusion.RepresentativeSet
import Canon.Lemmas.FurtherTheory.GFusion.TwistedScalars
import Canon.Lemmas.TensorCat.GCentre.Neutral
import Canon.Lemmas.TensorCat.GFusion.RepresentativeSet
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for fusion graded categories

* Real examples: `Vec_G^ω` of a finite group graded along a surjective homomorphism, in
  particular graded by `G` itself, where the component of `g` is represented by `δ_g`.
* An additive `G`-fusion category is a `G`-fusion category with finite direct sums. The category of
  the lines of a group is a `G`-fusion category, but not an additive one.
* Non-examples: `Vec_G^ω` graded along a homomorphism that is not surjective, and `Vec_G^ω` with
  scalars that act on the components through different automorphisms of the field.
* The unit object does not split, every object has a dual, the morphism spaces are finite
  dimensional, and the neutral component is a fusion category. Its dimension, the sum of the
  products of the left and the right dimensions of its representatives, does not depend on them; in
  a spherical category it is the sum of the squares of their dimensions.
* Every simple object is isomorphic to exactly one member of any representative set, and the unit
  object to itself.
* A part of a representative set needs simple objects of every degree, and the dual of an object
  of degree `g` has degree `g⁻¹`.
* A `G`-fusion grading is faithful; a representative family of a component of `Vec_G^ω` graded
  by `G` has exactly one member, isomorphic to `δ_g`, and along a homomorphism it has as many
  members as the fibre; outside the image nothing is representative.
* A representative family of the neutral component makes the endomorphisms of the unit scalars, so
  that there is none when the unit object splits.
-/

namespace TensorCat.GFusionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory VecG

universe w w' v u

section VecG

variable {k : Type w} [Field k] {G : Type u} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {Z : Type v} [Group Z]

/-- The lines over all fibres of a surjection from a finite group are a representative set of
the whole category: every vector space graded by the group is a sum of lines. -/
theorem isRepresentativeSet_fibres [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ) :
    (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSet k
      (fun z => Nat.card {g : G // φ g = z})
      fun z i => single k ω ((Finite.equivFin {g : G // φ g = z}).symm i).1 :=
  VecG.isRepresentativeSet_fibres φ hφ

/-- The lines over a fibre are the part of that degree of a representative set. -/
theorem isRepresentativeSimples_fibre [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ) (z : Z)
    {n : ℕ} (e : {g : G // φ g = z} ≃ Fin n) :
    (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z
      (fun i => single k ω (e.symm i).1) :=
  VecG.isRepresentativeSimples_fibre φ hφ z e

/-- `Vec_G^ω` graded along a surjection from a finite group is fusion graded. -/
theorem isGFusion_gradingOfHom [Finite G] (φ : G →* Z) (hφ : Function.Surjective φ) :
    (gradingOfHom (k := k) (ω := ω) φ).IsGFusion k :=
  VecG.isGFusion_gradingOfHom φ hφ

/-- `Vec_G^ω` of a finite group, graded by the group, is fusion graded. -/
theorem isGFusion_gradingOfHom_id [Finite G] :
    (gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).IsGFusion k :=
  isGFusion_gradingOfHom _ Function.surjective_id

/-- The line of degree `g` alone represents the component of degree `g`. -/
theorem isRepresentativeSimples_single [Finite G] (g : G) :
    (gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).IsRepresentativeSimples k g
      (fun _ : Fin 1 => single k ω g) := by
  let e : {x : G // (MonoidHom.id G) x = g} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨g, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact isRepresentativeSimples_fibre _ Function.surjective_id g e

end VecG

section General

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The members of a representative family are not zero. -/
theorem not_isZero_of_isRepresentativeSimples {γ : Grading G C} {g : G} {n : ℕ} {S : Fin n → C}
    (h : γ.IsRepresentativeSimples k g S) (i : Fin n) : ¬ IsZero (S i) := fun hz =>
  one_ne_zero ((h.end_scalar i).1 (hz.eq_of_src (algebraMap k (End (S i)) 1) _))

/-- A fusion graded category is faithfully graded. -/
theorem isFaithful_of_isGFusion [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
    (h : γ.IsGFusion k) : γ.IsFaithful := fun g => by
  obtain ⟨n, S, hS⟩ := h.exists_simples g
  exact ⟨S ⟨0, hS.nonempty⟩, hS.mem _, not_isZero_of_isRepresentativeSimples k hS _⟩

/-- Where the neutral component has a representative family the endomorphisms of the unit object
are exactly the scalars. -/
theorem unit_end_of_isRepresentativeSimples {γ : Grading G C} {n : ℕ} {S : Fin n → C}
    (h : γ.IsRepresentativeSimples k 1 S) : Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  obtain ⟨i, hi⟩ := h.unit_mem rfl
  exact hi ▸ h.end_scalar i

/-- The unit object itself is a member, and no copy of it: a member that is isomorphic to the unit
object is the unit object. -/
theorem eq_unit_of_iso {γ : Grading G C} {n : ℕ} {S : Fin n → C}
    (h : γ.IsRepresentativeSimples k 1 S) {i : Fin n} (e : S i ≅ 𝟙_ C) : S i = 𝟙_ C := by
  obtain ⟨j, hj⟩ := h.unit_mem rfl
  by_contra hi
  have h0 := h.eq_zero i j (fun hij => hi (hij ▸ hj)) (e.hom ≫ eqToHom hj.symm)
  refine Grading.id_ne_zero_of_end_bijective (h.end_scalar i) ?_
  calc 𝟙 (S i) = (e.hom ≫ eqToHom hj.symm) ≫ eqToHom hj ≫ e.inv := by simp
    _ = 0 := by rw [h0, zero_comp]

/-- The source's representative set: the families of all degrees make one set, with no non-zero
morphisms between different members, of which every object, homogeneous or not, is a finite
direct sum, and each simple object is isomorphic to exactly one member. -/
theorem exists_representativeSet [RightRigidCategory C] [PivotalCategoryB C]
    (γ : Grading G C) (hγ : γ.IsGFusion k) :
    ∃ (n : G → ℕ) (I : ∀ g, Fin (n g) → C),
      (∀ g, γ.IsRepresentativeSimples k g (I g)) ∧
      (∀ p q : Σ g, Fin (n g), p ≠ q → ∀ f : I p.1 p.2 ⟶ I q.1 q.2, f = 0) ∧
      (∀ X : C, ∃ (m : ℕ) (s : Fin m → Σ g, Fin (n g))
        (b : Bicone fun a => I (s a).1 (s a).2), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) ∧
      ∀ X : C, Function.Bijective (algebraMap k (End X)) →
        ∃! p : Σ g, Fin (n g), Nonempty (I p.1 p.2 ≅ X) :=
  ⟨hγ.rank, hγ.simples, hγ.isRepresentativeSimples, fun _ _ h f => hγ.simples_hom_eq_zero h f,
    hγ.exists_simples_bicone, fun _ h => hγ.existsUnique_simples_iso h⟩

/-- Every simple object is isomorphic to exactly one member of any representative set. -/
theorem existsUnique_iso {γ : Grading G C} {n : G → ℕ} {I : ∀ g, Fin (n g) → C}
    (h : γ.IsRepresentativeSet k n I) {X : C} (hX : Function.Bijective (algebraMap k (End X))) :
    ∃! p : Σ g, Fin (n g), Nonempty (I p.1 p.2 ≅ X) :=
  FurtherTheory.existsUnique_iso_of_isRepresentativeSet h hX

/-- The source's notion is recovered: homogeneous classes with its axioms and a representative set
`I`, in an additive pivotal category with a bilinear tensor product, give a fusion grading whose
components contain the classes and are represented by the parts of `I`. -/
theorem exists_isGFusion_of_representativeSet [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [HasFiniteBiproducts C] (P : G → ObjectProperty C)
    (hzero : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    {n : G → ℕ} (hpos : ∀ g, 0 < n g) (I : ∀ g, Fin (n g) → C) (hmem : ∀ g i, P g (I g i))
    (hunit : ∃ i, I 1 i = 𝟙_ C)
    (hend : ∀ g i, Function.Bijective (algebraMap k (End (I g i))))
    (horth : ∀ g i j, i ≠ j → ∀ f : I g i ⟶ I g j, f = 0)
    (hdec : ∀ X : C, ∃ (m : ℕ) (s : Fin m → Σ g, Fin (n g))
      (b : Bicone fun a => I (s a).1 (s a).2), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ γ : Grading G C, γ.IsGFusion k ∧ (∀ g X, P g X → γ.component g X) ∧
      ∀ g, γ.IsRepresentativeSimples k g (I g) := by
  obtain ⟨γ, hP, hI⟩ := Grading.exists_grading_of_simples (k := k) P hzero htensor hpos I hmem
    hunit hend horth hdec
  exact ⟨γ, ⟨‹MonoidalLinear k C›, γ.dual_mem, inferInstance, n, I,
    Grading.isRepresentativeSet_of_forall hI⟩, hP, hI⟩

/-- The two clauses of "additive `G`-fusion category" apart: direct sums, and the source's notion of
a `G`-fusion category, which does not ask for them. -/
theorem isGFusion_iff [RightRigidCategory C] [PivotalCategoryB C] (γ : Grading G C) :
    γ.IsGFusion k ↔ HasFiniteBiproducts C ∧ FurtherTheory.IsFusionGraded k γ :=
  FurtherTheory.isGFusion_iff

/-- The parts of all degrees of representative sets are again one representative set, so that
the parts may be chosen independently. -/
theorem isRepresentativeSet_iff {γ : Grading G C} {n : G → ℕ} {I : ∀ g, Fin (n g) → C} :
    γ.IsRepresentativeSet k n I ↔ ∀ g, γ.IsRepresentativeSimples k g (I g) :=
  ⟨fun h => h.isRepresentativeSimples, Grading.isRepresentativeSet_of_forall⟩

/-- Any member of one degree has a partner in every other degree: a part of a representative set
can only exist where every component has a simple object. -/
theorem exists_simple_of_isRepresentativeSimples {γ : Grading G C} {g : G} {n : ℕ} {S : Fin n → C}
    (h : γ.IsRepresentativeSimples k g S) (a : G) :
    ∃ X, γ.component a X ∧ Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨N, I, hI, -⟩ := h
  exact ⟨_, hI.mem a ⟨0, hI.nonempty a⟩, hI.end_scalar a _⟩

/-- The source's axiom on duals holds in a fusion graded category: the dual of an object of
degree `g` has degree `g⁻¹`. -/
theorem dual_mem [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
    (_h : γ.IsGFusion k) {g : G} {X : C} (hX : γ.component g X) :
    γ.component g⁻¹ (Xᘁ : C) := by
  have := γ.monoidalPreadditive
  obtain ⟨N, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (Xᘁ : C)
  refine γ.of_iso e.symm (γ.biproduct_mem g⁻¹ b hb fun j => ?_)
  by_cases hj : d j = g⁻¹
  · exact hj ▸ hY j
  refine γ.of_isZero g⁻¹ ((IsZero.iff_id_eq_zero _).2 ?_)
  have hne : d j * g ≠ 1 := fun e => hj (eq_inv_of_mul_eq_one_left e)
  have hsub : Subsingleton (Y j ⊗ X ⟶ 𝟙_ C) := ⟨fun u v => by
    rw [γ.eq_zero_of_ne hne (γ.tensor_mem (hY j) hX) γ.unit_mem u,
      γ.eq_zero_of_ne hne (γ.tensor_mem (hY j) hX) γ.unit_mem v]⟩
  have hι : b.ι j ≫ e.inv = 0 := by
    have h' := (tensorRightHomEquiv (Y j) X (Xᘁ : C) (𝟙_ C)).symm.injective
      (Subsingleton.elim _ _ :
        (tensorRightHomEquiv (Y j) X (Xᘁ : C) (𝟙_ C)).symm ((b.ι j ≫ e.inv) ≫ (λ_ _).inv) =
        (tensorRightHomEquiv (Y j) X (Xᘁ : C) (𝟙_ C)).symm 0)
    rw [← cancel_mono (λ_ (Xᘁ : C)).inv, h', zero_comp]
  calc 𝟙 (Y j) = (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j := by simp
    _ = 0 := by rw [hι, zero_comp]

end General

section Failures

variable {k : Type w} [Field k] {G : Type u} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {Z : Type v} [Group Z]

/-- A grading of `Vec_G^ω` along a homomorphism that is not surjective is not fusion graded. -/
theorem not_isGFusion_gradingOfHom (φ : G →* Z) (hφ : ¬ Function.Surjective φ) :
    ¬ (gradingOfHom (k := k) (ω := ω) φ).IsGFusion k := fun h =>
  hφ ((gradingOfHom_isFaithful_iff φ).1 (isFaithful_of_isGFusion k h))

/-- The lines graded by their labels are a `G`-fusion category, but not an additive one: there are
no direct sums. -/
theorem not_isGFusion_pointedSkel :
    ¬ (letI := PointedSkel.charPivotal (1 : G →* kˣ)
      (PointedSkel.grading k (MonoidHom.id G)).IsGFusion k) := fun h => by
  let := PointedSkel.charPivotal (1 : G →* kˣ)
  have := h.hasFiniteBiproducts
  have := hasZeroObject_of_hasFiniteBiproducts (PointedSkel k G)
  exact PointedSkel.not_isZero _ (isZero_zero (PointedSkel k G))

/-- The tensor product has to be bilinear: over a field with an automorphism there is a linear
structure on `Vec_G^ω`, other than the usual one, for which the lines still have scalar
endomorphisms but the category is not fusion graded. The scalars act on the parts of two degrees
through different automorphisms. -/
theorem exists_linear_not_isGFusion (σ : G → k ≃+* k) {g g' : G} (hσ : σ g ≠ σ g') :
    ∃ _ : Linear k (VecG k ω), (∀ h, Function.Bijective (algebraMap k (End (single k ω h)))) ∧
      ¬ (gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).IsGFusion k := by
  let L := FurtherTheory.twistedLinear (ω := ω) σ
  exact ⟨L, FurtherTheory.bijective_algebraMap_twistedLinear σ, fun h =>
    hσ (FurtherTheory.eq_of_monoidalLinear_twistedLinear σ h.linear g g')⟩

/-- Along a homomorphism that is not surjective no component has a part of a representative
set, not even one in the image, since the set would need simple objects of every degree. -/
theorem not_isRepresentativeSimples_gradingOfHom (φ : G →* Z) (hφ : ¬ Function.Surjective φ)
    (z : Z) {n : ℕ} (S : Fin n → VecG k ω) :
    ¬ (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z S := fun h => by
  refine hφ fun a => ?_
  obtain ⟨X, hX, hend⟩ := exists_simple_of_isRepresentativeSimples k h a
  obtain ⟨i⟩ := nonempty_ι_of_not_isZero (X := X) fun hz =>
    one_ne_zero (hend.1 (hz.eq_of_src (algebraMap k (End X) 1) _))
  exact ⟨_, hX i⟩

/-- Along a homomorphism that is not surjective there is no representative set. -/
theorem not_isRepresentativeSet_gradingOfHom (φ : G →* Z) (hφ : ¬ Function.Surjective φ)
    (n : Z → ℕ) (I : ∀ z, Fin (n z) → VecG k ω) :
    ¬ (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSet k n I := fun h =>
  not_isRepresentativeSimples_gradingOfHom φ hφ 1 _ (h.isRepresentativeSimples 1)

/-- Outside the image of the homomorphism of the grading no family is representative, the empty
one included. -/
theorem not_isRepresentativeSimples_of_not_mem_range (φ : G →* Z) {z : Z}
    (hz : z ∉ Set.range φ) {n : ℕ} (S : Fin n → VecG k ω) :
    ¬ (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z S := fun h => by
  obtain ⟨a⟩ := nonempty_ι_of_not_isZero
    (not_isZero_of_isRepresentativeSimples k h ⟨0, h.nonempty⟩)
  exact hz ⟨_, h.mem _ a⟩

/-- A representative family along a homomorphism has as many members as the fibre. -/
theorem card_fibre (φ : G →* Z) (z : Z) {n : ℕ} {S : Fin n → VecG k ω}
    (h : (gradingOfHom (k := k) (ω := ω) φ).IsRepresentativeSimples k z S) :
    Nat.card {g : G // φ g = z} = n := by
  obtain ⟨e, -⟩ := exists_equiv_fibre φ z h
  rw [← Nat.card_congr e, Nat.card_fin]

/-- A representative family of a component of `Vec_G^ω` graded by `G` has exactly one member,
which is isomorphic to the line of that degree. -/
theorem eq_one_and_iso_single (g : G) {n : ℕ} {S : Fin n → VecG k ω}
    (h : (gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).IsRepresentativeSimples k g S) :
    n = 1 ∧ ∀ i, Nonempty (S i ≅ single k ω g) := by
  have hne : ∀ i, Nonempty (S i).ι := fun i =>
    nonempty_ι_of_not_isZero (not_isZero_of_isRepresentativeSimples k h i)
  have hsub : Subsingleton (Fin n) := ⟨fun i j => by
    by_contra hij
    obtain ⟨a⟩ := hne i
    obtain ⟨b⟩ := hne j
    have hd : (S i).deg a = (S j).deg b := (h.mem i a).trans (h.mem j b).symm
    have h0 := h.eq_zero i j hij (proj (S i) a ≫ eqToHom (congrArg (single k ω) hd) ≫ incl (S j) b)
    have h1 := congrArg (fun f => incl (S i) a ≫ f ≫ proj (S j) b) h0
    simp only [Category.assoc, incl_proj, Category.comp_id, comp_zero, zero_comp] at h1
    rw [← Category.assoc, incl_proj, Category.id_comp] at h1
    exact id_single_ne_zero ((S i).deg a)
      (calc 𝟙 (single k ω ((S i).deg a))
          = eqToHom (congrArg (single k ω) hd) ≫ eqToHom (congrArg (single k ω) hd).symm := by simp
        _ = 0 := by rw [h1, zero_comp])⟩
  have hpos : 0 < n := by
    by_contra hn
    obtain rfl : n = 0 := by lia
    obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition (single k ω g) (fun _ => rfl)
    have : IsEmpty (Fin m) := ⟨fun a => Fin.elim0 (s a)⟩
    refine not_isZero_single g (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e)
    rw [← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
  refine ⟨by have := Fin.subsingleton_iff_le_one.1 hsub; lia, fun i => ?_⟩
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition (single k ω g) (fun _ => rfl)
  have hsum : ∑ a, e.hom ≫ b.π a ≫ b.ι a ≫ e.inv = 𝟙 (single k ω g) := by
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  obtain ⟨a, ha⟩ : ∃ a, e.hom ≫ b.π a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.sum_eq_zero fun a _ => by rw [← Category.assoc, hall a, zero_comp]] at hsum
    exact id_single_ne_zero g hsum.symm
  obtain rfl : i = s a := Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := (h.end_scalar (s a)).2 (b.ι a ≫ e.inv ≫ e.hom ≫ b.π a)
  have hid : b.ι a ≫ e.inv ≫ e.hom ≫ b.π a = 𝟙 (S (s a)) := by simp
  exact ⟨{ hom := b.ι a ≫ e.inv
           inv := e.hom ≫ b.π a
           hom_inv_id := by simp
           inv_hom_id := by
             obtain ⟨d, hd⟩ : ∃ d : k, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = d • 𝟙 (single k ω g) :=
               ⟨_, single_hom_eq_smul_id _⟩
             have h2 : d • (e.hom ≫ b.π a) = e.hom ≫ b.π a := by
               have := congrArg (fun f => f ≫ e.hom ≫ b.π a) hd
               simpa using this.symm
             have hd1 : d = 1 := by
               by_contra hne1
               have : (d - 1) • (e.hom ≫ b.π a) = 0 := by rw [sub_smul, one_smul, h2, sub_self]
               exact ha ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne1))
             rw [hd, hd1, one_smul] }⟩

end Failures

section UnitAndDuals

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- In a fusion graded category the unit object does not split: an idempotent endomorphism of it
is zero or the identity. -/
theorem unit_idempotent [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
    (h : γ.IsGFusion k) {e : End (𝟙_ C)} (he : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨c, rfl⟩ := h.unit_end.2 e
  rw [← map_mul] at he
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (h.unit_end.1 he) with rfl | rfl
  exacts [Or.inl (map_zero _), Or.inr (map_one _)]

/-- Non-example. Where the unit object splits, no family represents the neutral component. -/
theorem not_isRepresentativeSimples_of_split {γ : Grading G C} {e : End (𝟙_ C)} (he : e * e = e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) {n : ℕ} (S : Fin n → C) :
    ¬ γ.IsRepresentativeSimples k 1 S := fun h => by
  have hb := unit_end_of_isRepresentativeSimples k h
  obtain ⟨c, rfl⟩ := hb.2 e
  rw [← map_mul] at he
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hb.1 he) with rfl | rfl
  exacts [h0 (map_zero _), h1 (map_one _)]

/-- In a fusion graded category every object is in an exact pairing. -/
theorem exists_dual [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
    (h : γ.IsGFusion k) (X : C) : ∃ Y : C, Nonempty (ExactPairing X Y) := by
  obtain ⟨_⟩ := h.rigid
  exact ⟨Xᘁ, ⟨inferInstance⟩⟩

/-- The morphism spaces of a fusion graded category are finite dimensional. -/
theorem finite_hom [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
    (h : γ.IsGFusion k) (X Y : C) : Module.Finite k (X ⟶ Y) :=
  h.finite_hom X Y

/-- The neutral component of a fusion graded category is a fusion category in the usual sense. -/
theorem isFusion_component_one [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] {γ : Grading G C} (h : γ.IsGFusion k) :
    IsFusion k (γ.component 1).FullSubcategory :=
  h.isFusion_component_one

/-- The dimension of the neutral component, the sum of the products of the left and the right
dimensions of the representatives of degree `1`, does not depend on the representatives. -/
theorem existsUnique_dim_component_one [RightRigidCategory C] [PivotalCategoryB C]
    {γ : Grading G C} (h : γ.IsGFusion k) :
    ∃! d : k, ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, PivotalCategoryB.leftTrace (𝟙 (I i)) ≫ PivotalCategoryB.rightTrace (𝟙 (I i)) =
        d • 𝟙 (𝟙_ C) := by
  obtain ⟨m, S, hS⟩ := h.exists_simples 1
  obtain ⟨d, hd⟩ := h.unit_end.2
    (∑ i, PivotalCategoryB.leftTrace (𝟙 (S i)) ≫ PivotalCategoryB.rightTrace (𝟙 (S i)))
  rw [Algebra.algebraMap_eq_smul_one] at hd
  refine ⟨d, fun n I hI => ?_, fun c hc => h.unit_end.1 ?_⟩
  · obtain ⟨e, he⟩ := DefectTQFT.KirbyColour.exists_equiv hI hS
    refine Eq.trans (Fintype.sum_equiv e _ _ fun i => ?_) hd.symm
    obtain ⟨f⟩ := he i
    rw [← f.hom_inv_id, PivotalCategoryB.leftTrace_comp_comm, PivotalCategoryB.rightTrace_comp_comm,
      f.inv_hom_id]
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (hc m S hS).symm.trans hd.symm

/-- The dimension of the neutral component, as a fusion category, is the sum of the squares of the
dimensions of the representatives of degree `1`. -/
theorem categoryDim_component_one [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {γ : Grading G C}
    (h : γ.IsGFusion k) {n : ℕ} {I : Fin n → C} (hI : γ.IsRepresentativeSimples k 1 I) :
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ h => γ.rightDual_mem h
    PivotalCategoryB.categoryDim k
      (fun a : SimpleClass (γ.component 1).FullSubcategory => a.out) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 :=
  h.categoryDim_component_one hI

end UnitAndDuals

/-- The category of super vector spaces over `ℚ` is fusion graded by parity. -/
theorem isGFusion_superVectorSpaces :
    (gradingOfHom (k := ℚ) (ω := (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))
      (MonoidHom.id ℤˣ)).IsGFusion ℚ :=
  isGFusion_gradingOfHom_id

end TensorCat.GFusionSanity
