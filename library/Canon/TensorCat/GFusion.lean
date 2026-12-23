import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.PivotalRigid
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Fusion graded categories

* `TensorCat.Grading.IsRepresentativeSet`: a representative set of simple objects of a graded
  category, one finite family for each degree.
* `TensorCat.Grading.IsRepresentativeSimples`: the part of one degree of such a set.
* `TensorCat.Grading.IsGFusion`: a graded pivotal category is an additive `G`-fusion category.
-/

universe w w' v u

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The families `I g`, `g : G`, together form a representative set of simple objects of the
whole graded category: each family is finite and not empty and consists of objects of its degree
with scalar endomorphisms, the unit object is a member in degree `1`, any two different members,
of equal or of different degrees, have no non-zero morphism between them, and every object of
the category is the direct sum of a finite family of members.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: simple means that the endomorphisms are exactly the scalars; the ground ring is a field; the set is given as a finite sequence in each degree, and the conditions are meaningful for any graded monoidal category, pivotal or not. -/
structure IsRepresentativeSet (γ : Grading G C) (n : G → ℕ) (I : ∀ g, Fin (n g) → C) :
    Prop where
  /-- Each degree has a member. -/
  nonempty : ∀ g, 0 < n g
  /-- The unit object is a member of degree `1`. -/
  unit_mem : ∃ i, I 1 i = 𝟙_ C
  /-- The members are homogeneous, of their degree. -/
  mem : ∀ g i, γ.component g (I g i)
  /-- The endomorphisms of a member are exactly the scalars. -/
  end_scalar : ∀ g i, Function.Bijective (algebraMap k (End (I g i)))
  /-- Different members, of whatever degrees, have no non-zero morphisms between them. -/
  eq_zero : ∀ p q : Σ g, Fin (n g), p ≠ q → ∀ f : I p.1 p.2 ⟶ I q.1 q.2, f = 0
  /-- Every object is the direct sum of a finite family of members. -/
  exists_decomposition : ∀ X : C, ∃ (m : ℕ) (s : Fin m → Σ g, Fin (n g))
    (b : Bicone fun a => I (s a).1 (s a).2), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

/-- The family `S` is the part `I_g` of degree `g` of some representative set `I` of simple
objects of the whole graded category.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: simple means that the endomorphisms are exactly the scalars; the part is a finite sequence; the other parts of the set are not named, only asked to exist. -/
def IsRepresentativeSimples (γ : Grading G C) (g : G) {m : ℕ} (S : Fin m → C) : Prop :=
  ∃ (n : G → ℕ) (I : ∀ h, Fin (n h) → C), γ.IsRepresentativeSet k n I ∧
    ∃ e : n g = m, ∀ i, S (Fin.cast e i) = I g i

/-- A graded pivotal category over `k` is an additive `G`-fusion category: its tensor product is
bilinear, duals have inverse degrees, every finite family of objects has a direct sum, and it has a
representative set of simple objects. Without the direct sums it is a `G`-fusion category,
`FurtherTheory.IsFusionGraded`.

See more: turaev-virelizier-3-dimensional-homotopy p.7; turaev-virelizier-3-dimensional-homotopy p.5
Convention: the ground ring is a field; additivity is included: the theorems take additive `G`-fusion categories; components are taken saturated (closed under isomorphisms, sums, kernels, cokernels): the source's classes extend to these, with the same set. -/
structure IsGFusion [RightRigidCategory C] [PivotalCategoryB C] (γ : Grading G C) : Prop where
  /-- The tensor product is linear in each variable. -/
  linear : @MonoidalLinear k _ C _ _ _ _ γ.monoidalPreadditive
  /-- The dual of an object of degree `g` has degree `g⁻¹`. -/
  dual_mem : ∀ {g : G} {X : C}, γ.component g X → γ.component g⁻¹ (Xᘁ : C)
  /-- The category is additive: it has finite direct sums. -/
  hasFiniteBiproducts : HasFiniteBiproducts C
  /-- The category has a representative set of simple objects. -/
  exists_representativeSet :
    ∃ (n : G → ℕ) (I : ∀ g, Fin (n g) → C), γ.IsRepresentativeSet k n I

variable {k}

/-- Each degree of a representative set is the part of that degree of a representative set. -/
theorem IsRepresentativeSet.isRepresentativeSimples {γ : Grading G C} {n : G → ℕ}
    {I : ∀ g, Fin (n g) → C} (h : γ.IsRepresentativeSet k n I) (g : G) :
    γ.IsRepresentativeSimples k g (I g) :=
  ⟨n, I, h, rfl, fun _ => rfl⟩

omit [MonoidalCategory C] in
/-- An object with scalar endomorphisms is not a zero object. -/
theorem id_ne_zero_of_end_bijective {X : C}
    (h : Function.Bijective (algebraMap k (End X))) : 𝟙 X ≠ 0 := fun h0 => by
  refine one_ne_zero (α := k) (h.1 ?_)
  rw [map_one, map_zero]
  exact h0

namespace IsRepresentativeSimples

variable {γ : Grading G C} {g : G} {m : ℕ} {S : Fin m → C}

/-- A part of a representative set has a member. -/
theorem nonempty (h : γ.IsRepresentativeSimples k g S) : 0 < m := by
  obtain ⟨n, I, hI, rfl, -⟩ := h
  exact hI.nonempty g

/-- The part of degree `1` of a representative set contains the unit object. -/
theorem unit_mem (h : γ.IsRepresentativeSimples k g S) : g = 1 → ∃ i, S i = 𝟙_ C := by
  obtain ⟨n, I, hI, rfl, hS⟩ := h
  rintro rfl
  obtain ⟨i, hi⟩ := hI.unit_mem
  exact ⟨i, (hS i).trans hi⟩

/-- The members of the part of degree `g` have degree `g`. -/
theorem mem (h : γ.IsRepresentativeSimples k g S) : ∀ i, γ.component g (S i) := by
  obtain ⟨n, I, hI, rfl, hS⟩ := h
  obtain rfl : S = I g := funext hS
  exact hI.mem g

/-- The endomorphisms of a member of a part are exactly the scalars. -/
theorem end_scalar (h : γ.IsRepresentativeSimples k g S) :
    ∀ i, Function.Bijective (algebraMap k (End (S i))) := by
  obtain ⟨n, I, hI, rfl, hS⟩ := h
  obtain rfl : S = I g := funext hS
  exact hI.end_scalar g

/-- Different members of a part have no non-zero morphisms between them. -/
theorem eq_zero (h : γ.IsRepresentativeSimples k g S) :
    ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0 := by
  obtain ⟨n, I, hI, rfl, hS⟩ := h
  obtain rfl : S = I g := funext hS
  exact fun i j hij => hI.eq_zero ⟨g, i⟩ ⟨g, j⟩ fun e => hij (eq_of_heq (Sigma.mk.inj_iff.1 e).2)

/-- An object of degree `g` is a finite direct sum of members of the part of degree `g`. -/
theorem exists_decomposition (h : γ.IsRepresentativeSimples k g S) :
    ∀ X, γ.component g X → ∃ (l : ℕ) (s : Fin l → Fin m) (b : Bicone fun a => S (s a)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, I, hI, rfl, hS⟩ := h
  obtain rfl : S = I g := funext hS
  intro X hX
  obtain ⟨l, s, b, hb, ⟨e⟩⟩ := hI.exists_decomposition X
  have hdeg : ∀ a, (s a).1 = g := fun a => by
    by_contra hne
    refine id_ne_zero_of_end_bijective (hI.end_scalar _ (s a).2) ?_
    have h0 : b.ι a ≫ e.inv = 0 := γ.eq_zero_of_ne hne (hI.mem _ _) hX _
    calc 𝟙 (I (s a).1 (s a).2) = (b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by simp
      _ = 0 := by rw [h0, zero_comp]
  have hfun : ∀ a, ∃ i, s a = ⟨g, i⟩ := fun a => by
    rcases hs : s a with ⟨d, i⟩
    obtain rfl : d = g := by simpa [hs] using hdeg a
    exact ⟨i, rfl⟩
  choose t ht using hfun
  obtain rfl : s = fun a => ⟨g, t a⟩ := funext ht
  exact ⟨l, t, b, hb, ⟨e⟩⟩

end IsRepresentativeSimples

/-- A family of finite families, one in each degree, is a representative set when each has
members, all with scalar endomorphisms, orthogonal among themselves and summing to every object
of their degree, and the unit object occurs in degree `1`. -/
theorem isRepresentativeSet_of_components {γ : Grading G C} {n : G → ℕ}
    {I : ∀ g, Fin (n g) → C} (hpos : ∀ g, 0 < n g) (hunit : ∃ i, I 1 i = 𝟙_ C)
    (hmem : ∀ g i, γ.component g (I g i))
    (hend : ∀ g i, Function.Bijective (algebraMap k (End (I g i))))
    (horth : ∀ g i j, i ≠ j → ∀ f : I g i ⟶ I g j, f = 0)
    (hdec : ∀ g X, γ.component g X → ∃ (m : ℕ) (s : Fin m → Fin (n g))
      (b : Bicone fun a => I g (s a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    γ.IsRepresentativeSet k n I := by
  classical
  have hzero : ∀ p q : Σ g, Fin (n g), p ≠ q → ∀ f : I p.1 p.2 ⟶ I q.1 q.2, f = 0 := by
    rintro ⟨g, i⟩ ⟨g', j⟩ hne f
    by_cases hg : g = g'
    · subst hg
      exact horth g i j (fun e => hne (e ▸ rfl)) f
    · exact γ.eq_zero_of_ne hg (hmem g i) (hmem g' j) f
  refine ⟨hpos, hunit, hmem, hend, hzero, fun X => ?_⟩
  obtain ⟨N, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  choose m s b' hb' e' using fun i => hdec (d i) (Y i) (hY i)
  let E := (Fintype.equivFin (Σ i, Fin (m i))).symm
  let iP : ∀ p : Σ i, Fin (m i), I (d p.1) (s p.1 p.2) ⟶ X := fun p =>
    (b' p.1).ι p.2 ≫ (e' p.1).some.inv ≫ b.ι p.1 ≫ e.inv
  let pP : ∀ p : Σ i, Fin (m i), X ⟶ I (d p.1) (s p.1 p.2) := fun p =>
    e.hom ≫ b.π p.1 ≫ (e' p.1).some.hom ≫ (b' p.1).π p.2
  have h_self : ∀ p, iP p ≫ pP p = 𝟙 _ := fun p => by simp [iP, pP]
  have h_ne : ∀ p q, p ≠ q → iP p ≫ pP q = 0 := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ hne
    by_cases hi : i = i'
    · subst hi
      simp [iP, pP, bicone_ι_π_ne (b' i) (fun h => hne (h ▸ rfl) : l ≠ l')]
    · simp [iP, pP, bicone_ι_π_ne_assoc b hi]
  have htot : ∑ p, pP p ≫ iP p = 𝟙 X := by
    rw [Fintype.sum_sigma]
    have h : ∀ i, ∑ l, pP ⟨i, l⟩ ≫ iP ⟨i, l⟩ = e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := fun i => by
      calc _ = e.hom ≫ b.π i ≫ (e' i).some.hom ≫ (∑ l, (b' i).π l ≫ (b' i).ι l) ≫
            (e' i).some.inv ≫ b.ι i ≫ e.inv := by
            simp [iP, pP, Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [IsBilimit.total (hb' i).some]; simp
    simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb,
      Category.id_comp, Iso.hom_inv_id]
  let s' : Fin (Fintype.card (Σ i, Fin (m i))) → Σ g, Fin (n g) :=
    fun a => ⟨d (E a).1, s _ (E a).2⟩
  let c : Bicone fun a => I (s' a).1 (s' a).2 :=
    { pt := X
      π := fun a => pP (E a)
      ι := fun a => iP (E a)
      ι_π := fun a a' => by
        by_cases ha : a = a'
        · subst ha
          simpa using h_self (E a)
        · rw [dif_neg ha]
          exact h_ne _ _ fun h => ha (E.injective h) }
  exact ⟨_, s', c, ⟨isBilimitOfTotal c ((Equiv.sum_comp E (fun p => pP p ≫ iP p)).trans htot)⟩,
    ⟨Iso.refl X⟩⟩

/-- In the presence of a representative set, a family of objects of degree `g` with scalar
endomorphisms, orthogonal among themselves and summing to every object of degree `g`, is the part
of degree `g` of a representative set, provided it contains the unit object when `g = 1`. -/
theorem IsRepresentativeSet.isRepresentativeSimples_of_component {γ : Grading G C} {n : G → ℕ}
    {I : ∀ g, Fin (n g) → C} (h : γ.IsRepresentativeSet k n I) {g : G} {m : ℕ} {S : Fin m → C}
    (hpos : 0 < m) (hunit : g = 1 → ∃ i, S i = 𝟙_ C) (hmem : ∀ i, γ.component g (S i))
    (hend : ∀ i, Function.Bijective (algebraMap k (End (S i))))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdec : ∀ X, γ.component g X → ∃ (l : ℕ) (s : Fin l → Fin m)
      (b : Bicone fun a => S (s a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    γ.IsRepresentativeSimples k g S := by
  classical
  let P : G → Σ l, Fin l → C := Function.update (fun d => ⟨n d, I d⟩) g ⟨m, S⟩
  let Q : G → (Σ l, Fin l → C) → Prop := fun d x =>
    0 < x.1 ∧ (d = 1 → ∃ i, x.2 i = 𝟙_ C) ∧ (∀ i, γ.component d (x.2 i)) ∧
      (∀ i, Function.Bijective (algebraMap k (End (x.2 i)))) ∧
      (∀ i j, i ≠ j → ∀ f : x.2 i ⟶ x.2 j, f = 0) ∧
      ∀ X, γ.component d X → ∃ (l : ℕ) (s : Fin l → Fin x.1)
        (b : Bicone fun a => x.2 (s a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)
  have hP : ∀ d, Q d (P d) := fun d => by
    rcases eq_or_ne d g with rfl | hd
    · simp only [P, Function.update_self]
      exact ⟨hpos, hunit, hmem, hend, horth, hdec⟩
    · simp only [P, Function.update_of_ne hd]
      have hI := h.isRepresentativeSimples d
      exact ⟨hI.nonempty, hI.unit_mem, hI.mem, hI.end_scalar, hI.eq_zero, hI.exists_decomposition⟩
  refine ⟨fun d => (P d).1, fun d => (P d).2, isRepresentativeSet_of_components
    (fun d => (hP d).1) ((hP 1).2.1 rfl) (fun d => (hP d).2.2.1) (fun d => (hP d).2.2.2.1)
    (fun d => (hP d).2.2.2.2.1) (fun d => (hP d).2.2.2.2.2), ?_⟩
  have hx : ∀ x : Σ l, Fin l → C, x = ⟨m, S⟩ →
      ∃ e : x.1 = m, ∀ i, S (Fin.cast e i) = x.2 i := by
    rintro _ rfl
    exact ⟨rfl, fun _ => rfl⟩
  exact hx _ (Function.update_self ..)

/-- Parts of representative sets, one of each degree, together form a representative set. -/
theorem isRepresentativeSet_of_forall {γ : Grading G C} {n : G → ℕ} {I : ∀ g, Fin (n g) → C}
    (h : ∀ g, γ.IsRepresentativeSimples k g (I g)) : γ.IsRepresentativeSet k n I :=
  isRepresentativeSet_of_components (fun g => (h g).nonempty) ((h 1).unit_mem rfl)
    (fun g => (h g).mem) (fun g => (h g).end_scalar) (fun g => (h g).eq_zero)
    (fun g => (h g).exists_decomposition)

section Fusion

variable [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

/-- Every degree of a fusion graded category has a part of a representative set. -/
theorem IsGFusion.exists_simples (h : γ.IsGFusion k) (g : G) :
    ∃ (m : ℕ) (S : Fin m → C), γ.IsRepresentativeSimples k g S := by
  obtain ⟨n, I, hI⟩ := h.exists_representativeSet
  exact ⟨n g, I g, hI.isRepresentativeSimples g⟩

variable (k) in
/-- In a fusion graded category the endomorphisms of the unit object are exactly the scalars. -/
theorem IsGFusion.unit_end (h : γ.IsGFusion k) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  obtain ⟨n, I, hI⟩ := h.exists_representativeSet
  obtain ⟨i, hi⟩ := hI.unit_mem
  exact hi ▸ hI.end_scalar 1 i

/-- A fusion graded category is rigid. -/
theorem IsGFusion.rigid (_h : γ.IsGFusion k) : Nonempty (RigidCategory C) :=
  ⟨PivotalCategoryB.rigidCategory C⟩

end Fusion

end TensorCat.Grading
