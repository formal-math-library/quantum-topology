/-
Adjoints of 1-morphisms of a bicategory from adjunctions for a second system of constraints, whose
zigzags are natural in the 1-morphism.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Constraints

/-!
# Natural zigzags

Let a bicategory have a second system of associators and unitors with the same composites. The
zigzag, formed with the constraints of the bicategory, of an adjunction for the second system does
not depend on the adjunction and is natural in the left member. So one with a section is
invertible, and the 1-morphisms of a class closed under composition have both adjoints in it as
soon as such endomorphisms of its loops at one object are invertible and every member can be
whiskered from that object so that invertible endomorphisms are detected.

* `RigidField.IsStandard`: adjunctions for the second system.
* `RigidField.standard_zigzag_naturality`: naturality of the zigzags.
* `RigidField.isIso_whiskerLeft_zigzag`: whiskered by a left adjoint, a zigzag is invertible.
* `RigidField.exists_adjunctions_of_class`: the criterion.
-/

namespace BraidedDualizability.RigidField

open CategoryTheory Bicategory Category ThreeCells TwoCells

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section Mate

variable {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- The mate of a 2-morphism between left adjoints satisfies both equations of mates. -/
theorem exists_mate (adj : f ⊣ g) (adj' : f' ⊣ g') (F : f ⟶ f') :
    ∃ j : g' ⟶ g, adj'.unit ≫ f' ◁ j = adj.unit ≫ F ▷ g ∧
      j ▷ f ≫ adj.counit = g' ◁ F ≫ adj'.counit := by
  obtain ⟨j, hj⟩ :=
    (Adjunction.unit_comp_whiskerLeft_bijective adj' g).2 (adj.unit ≫ F ▷ g)
  have hj' : adj'.unit ≫ f' ◁ j = adj.unit ≫ F ▷ g := hj
  refine ⟨j, hj', ?_⟩
  have e : j = 𝟙 g' ⊗≫ g' ◁ (adj'.unit ≫ f' ◁ j) ⊗≫ adj'.counit ▷ g ⊗≫ 𝟙 g := by
    calc j = 𝟙 g' ⊗≫ rightZigzag adj'.unit adj'.counit ⊗≫ j := by
          rw [adj'.right_triangle]; bicategory
      _ = 𝟙 g' ⊗≫ g' ◁ adj'.unit ⊗≫ (adj'.counit ▷ g' ≫ 𝟙 b ◁ j) ⊗≫ 𝟙 g := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [e, hj']
  calc (𝟙 g' ⊗≫ g' ◁ (adj.unit ≫ F ▷ g) ⊗≫ adj'.counit ▷ g ⊗≫ 𝟙 g) ▷ f ≫ adj.counit
      = 𝟙 _ ⊗≫ g' ◁ adj.unit ▷ f ⊗≫
          ((g' ◁ F ≫ adj'.counit) ▷ (g ≫ f) ≫ 𝟙 b ◁ adj.counit) ⊗≫ 𝟙 (𝟙 b) := by bicategory
    _ = 𝟙 _ ⊗≫ g' ◁ leftZigzag adj.unit adj.counit ⊗≫ (g' ◁ F ≫ adj'.counit) := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- Two pairs connected by a mate have zigzags natural in the 2-morphism, whatever the zigzags
are. -/
theorem zigzag_naturality_of_mate {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b} {η' : 𝟙 a ⟶ f' ≫ g'}
    {ε' : g' ≫ f' ⟶ 𝟙 b} (F : f ⟶ f') (j : g' ⟶ g) (h₁ : η' ≫ f' ◁ j = η ≫ F ▷ g)
    (h₂ : j ▷ f ≫ ε = g' ◁ F ≫ ε') : zigzag η ε ≫ F = F ≫ zigzag η' ε' := by
  symm
  calc F ≫ zigzag η' ε'
      = 𝟙 f ⊗≫ (𝟙 a ◁ F ≫ η' ▷ f') ⊗≫ f' ◁ ε' ⊗≫ 𝟙 f' := by
        simp only [zigzag]; bicategory
    _ = 𝟙 f ⊗≫ η' ▷ f ⊗≫ f' ◁ (g' ◁ F ≫ ε') ⊗≫ 𝟙 f' := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 f ⊗≫ (η' ≫ f' ◁ j) ▷ f ⊗≫ f' ◁ ε ⊗≫ 𝟙 f' := by
        rw [← h₂]; bicategory
    _ = 𝟙 f ⊗≫ η ▷ f ⊗≫ (F ▷ (g ≫ f) ≫ f' ◁ ε) ⊗≫ 𝟙 f' := by
        rw [h₁]; bicategory
    _ = zigzag η ε ≫ F := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

end Mate

variable (K : Constraints B)

/-- A unit and a counit that form an adjunction for the constraints of `K`. -/
def IsStandard {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : Prop :=
  η ▷ f ≫ (K.associator f g f).hom ≫ f ◁ ε =
      (K.leftUnitor f).hom ≫ (K.rightUnitor f).inv ∧
    g ◁ η ≫ (K.associator g f g).inv ≫ ε ▷ g =
      (K.rightUnitor g).hom ≫ (K.leftUnitor g).inv

variable {K} {f f' : a ⟶ b} {g g' : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
  {η' : 𝟙 a ⟶ f' ≫ g'} {ε' : g' ≫ f' ⟶ 𝟙 b}

/-- The adjunction of the bicategory with the constraints of `K`. -/
theorem IsStandard.exists_adjunction (h : IsStandard K η ε) :
    ∃ adj : @Bicategory.Adjunction B K.bicategory a b f g,
      @Bicategory.Adjunction.unit B K.bicategory a b f g adj = η ∧
        @Bicategory.Adjunction.counit B K.bicategory a b f g adj = ε :=
  letI := K.bicategory
  ⟨{ unit := η
     counit := ε
     left_triangle := by simp [leftZigzag, bicategoricalComp]; exact h.1
     right_triangle := by simp [rightZigzag, bicategoricalComp]; exact h.2 }, rfl, rfl⟩

/-- An adjunction for `K` is a split pair. -/
theorem IsStandard.isSplitPair (h : IsStandard K η ε) : IsSplitPair η ε :=
  K.isSplitPair h.1 h.2

/-- The zigzags of adjunctions for `K` are natural. -/
theorem standard_zigzag_naturality (h : IsStandard K η ε) (h' : IsStandard K η' ε')
    (F : f ⟶ f') : zigzag η ε ≫ F = F ≫ zigzag η' ε' := by
  obtain ⟨adj, rfl, rfl⟩ := h.exists_adjunction
  obtain ⟨adj', rfl, rfl⟩ := h'.exists_adjunction
  obtain ⟨j, h₁, h₂⟩ := @exists_mate B K.bicategory a b f f' g g' adj adj' F
  exact zigzag_naturality_of_mate F j h₁ h₂

/-- A zigzag of an adjunction for `K` that has a section is invertible. -/
theorem isIso_zigzag_of_section (h : IsStandard K η ε) (s : f ⟶ f)
    (hs : s ≫ zigzag η ε = 𝟙 f) : IsIso (zigzag η ε) :=
  ⟨s, (standard_zigzag_naturality h h s).trans hs, hs⟩

/-- An adjunction for `K` with invertible zigzag gives one in the bicategory. -/
theorem IsStandard.nonempty_adjunction (h : IsStandard K η ε) [IsIso (zigzag η ε)] :
    Nonempty (f ⊣ g) :=
  IsUniversalPair.nonempty_adjunction (ε := ε) h.isSplitPair.isIso_of_unit

/-- If the left member of an adjunction for `K` is a left adjoint, the zigzag is invertible. -/
theorem IsStandard.isIso_zigzag (h : IsStandard K η ε) [IsLeftAdjoint f] :
    IsIso (zigzag η ε) := by
  obtain ⟨s, hs⟩ := h.isSplitPair.toIsUniversalPair.exists_comp_zigzag_eq
    (Adjunction.ofIsLeftAdjoint f) (𝟙 f)
  exact isIso_zigzag_of_section h s hs

/-- Whiskered by a left adjoint `r` whose composite with the left member of an adjunction for `K`
is again a left adjoint, as is the right adjoint of `r`, the zigzag is invertible. -/
theorem isIso_whiskerLeft_zigzag (h : IsStandard K η ε) {c : B} {r : c ⟶ a} {G : a ⟶ c}
    (adj : r ⊣ G) [IsLeftAdjoint G] [IsLeftAdjoint (r ≫ f)]
    (hX : ∃ (X' : b ⟶ a) (ηX : 𝟙 a ⟶ (G ≫ r ≫ f) ≫ X') (εX : X' ≫ (G ≫ r ≫ f) ⟶ 𝟙 b),
      IsStandard K ηX εX) :
    IsIso (r ◁ zigzag η ε) := by
  obtain ⟨X', ηX, εX, hX⟩ := hX
  let adjX := (Adjunction.ofIsLeftAdjoint G).comp (Adjunction.ofIsLeftAdjoint (r ≫ f))
  have := IsLeftAdjoint.mk adjX
  have := hX.isIso_zigzag
  let e : G ≫ r ≫ f ⟶ f := (α_ G r f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom
  obtain ⟨k, hk⟩ := h.isSplitPair.toIsUniversalPair.exists_comp_zigzag_eq adjX e
  let F : G ≫ r ≫ f ⟶ G ≫ r ≫ f := G ◁ r ◁ zigzag η ε
  have he : F ≫ e = e ≫ zigzag η ε := by
    calc F ≫ e = 𝟙 _ ⊗≫ ((G ≫ r) ◁ zigzag η ε ≫ adj.counit ▷ f) ⊗≫ 𝟙 f := by
          simp only [F, e]; bicategory
      _ = _ := by rw [whisker_exchange]; simp only [e]; bicategory
  have hF : F ≫ k = e := by
    rw [← cancel_epi (zigzag ηX εX), ← assoc, standard_zigzag_naturality hX hX F, assoc,
      standard_zigzag_naturality hX h k, hk, he]
    exact (standard_zigzag_naturality hX h e).symm
  refine ⟨(λ_ _).inv ≫ adj.unit ▷ (r ≫ f) ≫ (α_ r G (r ≫ f)).hom ≫ r ◁ k, ?_, ?_⟩
  · calc r ◁ zigzag η ε ≫ (λ_ _).inv ≫ adj.unit ▷ (r ≫ f) ≫ (α_ r G (r ≫ f)).hom ≫ r ◁ k
        = 𝟙 _ ⊗≫ (𝟙 c ◁ (r ◁ zigzag η ε) ≫ adj.unit ▷ (r ≫ f)) ⊗≫ r ◁ k ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ (r ≫ f) ⊗≫ r ◁ (F ≫ k) := by
          rw [whisker_exchange]; simp only [F]; bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ f ⊗≫ 𝟙 _ := by
          rw [hF]; simp only [e, leftZigzag]; bicategory
      _ = 𝟙 _ := by rw [adj.left_triangle]; bicategory
  · calc ((λ_ _).inv ≫ adj.unit ▷ (r ≫ f) ≫ (α_ r G (r ≫ f)).hom ≫ r ◁ k) ≫ r ◁ zigzag η ε
        = 𝟙 _ ⊗≫ adj.unit ▷ (r ≫ f) ⊗≫ r ◁ (k ≫ zigzag η ε) := by bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ f ⊗≫ 𝟙 _ := by
          rw [hk]; simp only [e, leftZigzag]; bicategory
      _ = 𝟙 _ := by rw [adj.left_triangle]; bicategory

/-- Let `Q` be a class of 1-morphisms closed under composition and containing the identity of `c`.
The members of `Q` have both adjoints in `Q` if each is both members of adjunctions for `K` in `Q`,
natural endomorphisms of the loops in `Q` at `c` that are invertible at the identity are invertible,
and every member of `Q` can be whiskered by one from `c` detecting invertible endomorphisms. -/
theorem exists_adjunctions_of_class (c : B) (K : Constraints B) (Q : ∀ ⦃a b : B⦄, (a ⟶ b) → Prop)
    (hid : Q (𝟙 c))
    (hcomp : ∀ {a b d : B} {f : a ⟶ b} {g : b ⟶ d}, Q f → Q g → Q (f ≫ g))
    (hleft : ∀ {a b : B} (f : a ⟶ b), Q f →
      ∃ g : b ⟶ a, Q g ∧ ∃ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b), IsStandard K η ε)
    (hright : ∀ {a b : B} (g : b ⟶ a), Q g →
      ∃ f : a ⟶ b, Q f ∧ ∃ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b), IsStandard K η ε)
    (hloop : ∀ z : ∀ M : c ⟶ c, Q M → (M ⟶ M),
      (∀ {M N : c ⟶ c} (hM : Q M) (hN : Q N) (F : M ⟶ N), z M hM ≫ F = F ≫ z N hN) →
      IsIso (z (𝟙 c) hid) → ∀ M hM, IsIso (z M hM))
    (hdetect : ∀ {a b : B} (f : a ⟶ b), Q f → ∃ r : c ⟶ a, Q r ∧
      ∀ z : f ⟶ f, IsIso (r ◁ z) → IsIso z) :
    ∀ {a b : B} (f : a ⟶ b), Q f →
      (∃ g, Q g ∧ Nonempty (f ⊣ g)) ∧ ∃ g, Q g ∧ Nonempty (g ⊣ f) := by
  choose R hQ η ε hR using fun (a b : B) (f : a ⟶ b) (hf : Q f) => hleft f hf
  have loops : ∀ (M : c ⟶ c) (hM : Q M), IsIso (zigzag (η c c M hM) (ε c c M hM)) :=
    hloop (fun M hM => zigzag (η c c M hM) (ε c c M hM))
      (fun hM hN F => standard_zigzag_naturality (hR c c _ hM) (hR c c _ hN) F)
      (have : IsLeftAdjoint (𝟙 c : c ⟶ c) := IsLeftAdjoint.mk (Adjunction.id c)
       (hR c c (𝟙 c) hid).isIso_zigzag)
  have loopL : ∀ M : c ⟶ c, Q M → IsLeftAdjoint M := fun M hM => by
    have := loops M hM
    exact IsLeftAdjoint.mk (hR c c M hM).nonempty_adjunction.some
  have loopR : ∀ M : c ⟶ c, Q M → IsRightAdjoint M := fun M hM => by
    obtain ⟨f, hf, η', ε', h⟩ := hright M hM
    have := loopL f hf
    have := h.isIso_zigzag
    exact IsRightAdjoint.mk h.nonempty_adjunction.some
  have fromC : ∀ {a : B} (f : c ⟶ a) (hf : Q f), Nonempty (f ⊣ R c a f hf) := by
    intro a f hf
    have h := hR c a f hf
    have := loopL (f ≫ R c a f hf) (hcomp hf (hQ c a f hf))
    obtain ⟨q, hq⟩ :=
      h.isSplitPair.toIsUniversalPair.exists_comp_zigzag_eq_id h.isSplitPair.exists_section
    have := isIso_zigzag_of_section h q hq
    exact h.nonempty_adjunction
  have toC : ∀ {a : B} (f : a ⟶ c), Q f → IsLeftAdjoint f := by
    intro a f hf
    have h := hR a c f hf
    have := loopL (R a c f hf ≫ f) (hcomp (hQ a c f hf) hf)
    have := loopR (R a c f hf ≫ f) (hcomp (hQ a c f hf) hf)
    obtain ⟨q, hq⟩ :=
      exists_comp_zigzag_eq_id' h.isSplitPair.toIsUniversalPair h.isSplitPair.exists_retraction
    have := isIso_zigzag_of_section h q hq
    exact IsLeftAdjoint.mk h.nonempty_adjunction.some
  have all : ∀ {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η₀ : 𝟙 a ⟶ f ≫ g} {ε₀ : g ≫ f ⟶ 𝟙 b},
      Q f → IsStandard K η₀ ε₀ → Nonempty (f ⊣ g) := by
    intro a b f g η₀ ε₀ hf h
    obtain ⟨r, hr, hd⟩ := hdetect f hf
    obtain ⟨adj⟩ := fromC r hr
    have := toC _ (hQ c a r hr)
    have := IsLeftAdjoint.mk (fromC (r ≫ f) (hcomp hr hf)).some
    obtain ⟨X', -, hX⟩ := hleft _ (hcomp (hQ c a r hr) (hcomp hr hf))
    have := hd (zigzag η₀ ε₀) (isIso_whiskerLeft_zigzag h adj ⟨X', hX⟩)
    exact h.nonempty_adjunction
  intro a b f hf
  obtain ⟨g, hg, _, _, h⟩ := hleft f hf
  obtain ⟨e, he, _, _, h'⟩ := hright f hf
  exact ⟨⟨g, hg, all hf h⟩, e, he, all he h'⟩

end BraidedDualizability.RigidField
