/-
Tests for the Γ-category of a symmetric monoidal category.
-/
import Canon.AlgebraicTopology.Spectrum.GammaSpace.GroupCompletion
import Canon.Lemmas.Links3.HigherCategory.GammaCategory
import Canon.Lemmas.Links3.HigherCategory.OrderedSums
import Canon.Published3.HigherCategory.GammaCategory

/-!
# Tests for the Γ-category of a symmetric monoidal category

* The Γ-category is special: over the one-point set there is only one sum diagram, and the sum
  diagrams over a wedge are the pairs of sum diagrams.
* A pointed map acts by tensor products.
* For the natural numbers there is a map from the sum diagram `0` to every other one, but none back,
  and the pointed map that identifies two elements takes the numbers `2` and `3` to `5`.
-/

namespace Published3.GammaCategorySanity

universe v u

open CategoryTheory MonoidalCategory FinBasedSet SumDiagrams

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

variable {C} in
/-- Property: over a set with only the base point there is one sum diagram, with one map to itself.
-/
theorem eq_and_subsingleton_hom {A : FinitePointed} (h : ∀ a : A.obj.X, a = A.obj.point)
    (X Y : (gammaCategory C).obj A) : X = Y ∧ Subsingleton (X ⟶ Y) := by
  have hI (S : UnbasedSet A) : S.1 = ∅ := Set.eq_empty_of_forall_notMem fun a ha => S.2 (h a ▸ ha)
  refine ⟨?_, ⟨fun u v => SumDiagrams.hom_ext fun a ha => absurd (h a) ha⟩⟩
  obtain ⟨X, σ, hX, hσ, c, a⟩ := X
  obtain ⟨Y, τ, hY, hτ, c', a'⟩ := Y
  obtain rfl : X = Y := funext fun S => (hX (hI S)).trans (hY (hI S)).symm
  have h' : @σ = @τ := by
    funext S T R h hR
    obtain rfl : S = R := Subtype.ext ((hI S).trans (hI R).symm)
    exact Iso.ext ((hσ (hI T) h hR).trans (hτ (hI T) h hR).symm)
  subst h'
  rfl

/-- Property: the sum diagrams over the wedge of two finite pointed sets are the pairs of sum
diagrams over them. -/
theorem isEquivalence_wedge (A B : FinitePointed) :
    (((gammaCategory C).map (wedgeFst A B)).toFunctor.prod'
      ((gammaCategory C).map (wedgeSnd A B)).toFunctor).IsEquivalence := by
  let i : {a // a ≠ A.obj.point} ⊕ {b // b ≠ B.obj.point} → {d // d ≠ (wedge A B).obj.point} :=
    Sum.elim (fun a => ⟨⟨(a.1, B.obj.point), Or.inr rfl⟩, fun h => a.2 (congrArg (·.1.1) h)⟩)
      fun b => ⟨⟨(A.obj.point, b.1), Or.inl rfl⟩, fun h => b.2 (congrArg (·.1.2) h)⟩
  have hi : Function.Bijective i := by
    refine ⟨?_, ?_⟩
    · rintro (a | b) (a' | b') h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (·.1.1.1) h))
      · exact absurd (congrArg (·.1.1.1) h) a.2
      · exact absurd (congrArg (·.1.1.1) h).symm a'.2
      · exact congrArg Sum.inr (Subtype.ext (congrArg (·.1.1.2) h))
    · rintro ⟨⟨⟨a, b⟩, h' | h'⟩, h⟩
      · exact ⟨.inr ⟨b, fun hb => h (Subtype.ext (Prod.ext h' hb))⟩,
          Subtype.ext (Subtype.ext (Prod.ext h'.symm rfl))⟩
      · exact ⟨.inl ⟨a, fun ha => h (Subtype.ext (Prod.ext ha h'))⟩,
          Subtype.ext (Subtype.ext (Prod.ext rfl h'.symm))⟩
  refine SumDiagrams.isEquivalence_prod'_map C _ _ (Equiv.ofBijective i hi) (fun a d => ?_)
    fun b d => ?_
  · refine ⟨fun h => Subtype.ext (Prod.ext h (d.2.resolve_left fun h' => a.2 ?_)), ?_⟩
    · exact h.symm.trans h'
    · rintro rfl
      rfl
  · refine ⟨fun h => Subtype.ext (Prod.ext (d.2.resolve_right fun h' => b.2 ?_) h), ?_⟩
    · exact h.symm.trans h'
    · rintro rfl
      rfl

variable {C} in
/-- Value: a pointed map acts by tensor products.  If it takes the elements `a` and `b`, and no
other, to `c`, then the object at `{c}` of the image is the tensor product of those at `{a}` and
`{b}`. -/
theorem nonempty_map_obj_iso {A B : FinitePointed} (f : A ⟶ B) {a b : A.obj.X} {c : B.obj.X}
    (ha : a ≠ A.obj.point) (hb : b ≠ A.obj.point) (hc : c ≠ B.obj.point) (hab : a ≠ b)
    (h : ∀ x, f.hom.toFun x = c ↔ x = a ∨ x = b) (X : SumDiagram C A) :
    Nonempty ((value C B c hc).obj (((gammaCategory C).map f).toFunctor.obj X) ≅
      (value C A a ha).obj X ⊗ (value C A b hb).obj X) :=
  ⟨(X.sum (S := single a ha) (T := single b hb) (R := (single c hc).preimage f)
    (Set.disjoint_singleton.2 hab) (Set.ext fun x => (h x).symm)).symm⟩

end General

/-! ### The natural numbers -/

section Natural

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- Example: from the sum diagram `0` in the natural numbers there is a map to every other one. -/
theorem exists_forall_nonempty_hom :
    ∃ X : (gammaCategory ℕ).obj (plus 1), ∀ Y, Nonempty (X ⟶ Y) :=
  ⟨OrderedSums.sums rfl (fun _ _ => rfl) 0, fun _ => OrderedSums.nonempty_hom_iff.2 fun a ha =>
    (OrderedSums.sums_single rfl (fun _ _ => rfl) 0 a ha).trans_le (Nat.zero_le _)⟩

/-- Non-example: no sum diagram in the natural numbers receives a map from every other one. -/
theorem not_exists_forall_nonempty_hom :
    ¬ ∃ X : (gammaCategory ℕ).obj (plus 1), ∀ Y, Nonempty (Y ⟶ X) := by
  rintro ⟨X, hX⟩
  let x := (value ℕ (plus 1) (some 0) (Option.some_ne_none 0)).obj X
  have h := OrderedSums.nonempty_hom_iff.1
    (hX (OrderedSums.sums rfl (fun _ _ => rfl) fun _ => x + 1)) (some 0) (Option.some_ne_none 0)
  exact Nat.not_succ_le_self x ((OrderedSums.sums_single (A := plus 1) rfl (fun _ _ => rfl) _ _
    (Option.some_ne_none 0)).symm.trans_le h)

/-- Value: over the set with only the base point there is one sum diagram in the natural numbers. -/
theorem eq_of_plus_zero_nat (X Y : (gammaCategory ℕ).obj (plus 0)) : X = Y :=
  (eq_and_subsingleton_hom (C := ℕ) (fun a : Option (Fin 0) => Subsingleton.elim a none) X Y).1

/-- Value: the pointed map that identifies two elements takes the numbers `2` and `3` to `5`. -/
theorem map_foldTwo_nat (X : (gammaCategory ℕ).obj (plus 2))
    (h₀ : (value ℕ (plus 2) (some 0) (Option.some_ne_none 0)).obj X = 2)
    (h₁ : (value ℕ (plus 2) (some 1) (Option.some_ne_none 1)).obj X = 3) :
    (value ℕ (plus 1) (some 0) (Option.some_ne_none 0)).obj
      (((gammaCategory ℕ).map foldTwo).toFunctor.obj X) = 5 := by
  obtain ⟨i⟩ := nonempty_map_obj_iso (C := ℕ) foldTwo (a := some 0) (b := some 1) (c := some 0)
    (Option.some_ne_none 0) (Option.some_ne_none 1) (Option.some_ne_none 0) (by simp)
    (fun x => by
      rcases x with _ | x
      · simp [foldTwo]
      · fin_cases x <;> simp [foldTwo]) X
  refine (le_antisymm (leOfHom i.hom) (leOfHom i.inv)).trans ?_
  exact (congrArg₂ (· + ·) h₀ h₁)

end Natural

end Published3.GammaCategorySanity
