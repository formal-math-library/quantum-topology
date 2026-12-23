/-
Tests for maps on the spaces of uni-trivalent graphs and for the disjoint union of classes.
-/
import Canon.Jacobi.Union
import Canon.Lemmas.Links2.UniTrivalent.FamilyClass
import Canon.Published2.UniTrivalent.FamilyClass
import Canon.Published2.UniTrivalent.FamilyUnion.Sanity

/-!
# Tests for the disjoint union of classes of uni-trivalent graphs

* A function of graphs extends to the space of graphs if and only if it respects the relations, and
  then in one way only.
* The union of the classes of graphs is the class of their disjoint union.  For two classes it is
  the disjoint union of the library, for no class the class of the empty diagram, which is not zero.
-/

namespace Published2.UniTrivalent.FamilyClassSanity

open Jacobi

section Extend

variable {R : Type*} [CommRing R] {L : Type*} [DecidableEq L] {N : Type*} [AddCommGroup N]
  [Module R N]

/-- The extension has the given values. -/
theorem extend_of (f : ∀ n, Diagram (Fin n) L → N) (h₁ h₂ h₃) (n : ℕ) (D : Diagram (Fin n) L) :
    extend (R := R) f h₁ h₂ h₃ (Space.of R n D) = f n D :=
  Space.lift_of f h₁ h₂ h₃ n D

/-- A function of graphs extends to the space of graphs modulo AS and IHX exactly if it respects the
relations, and the extension is unique. -/
theorem existsUnique_linearMap_iff (f : ∀ n, Diagram (Fin n) L → N) :
    (∃! g : Space R L →ₗ[R] N, ∀ n D, g (Space.of R n D) = f n D) ↔
      (∀ n D (e : Equiv.Perm (Fin n)), f n (D.relabel e) = f n D) ∧
      (∀ n D (v : Fin n) (i j : Fin 3), i ≠ j →
        f n (D.conj (Equiv.swap (.inl (v, i)) (.inl (v, j)))) = -f n D) ∧
      ∀ n D (v w : Fin n), v ≠ w → D.pair (.inl (v, 0)) = .inl (w, 0) →
        f n D = f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 1)))) +
          f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 2)))) := by
  constructor
  · rintro ⟨g, hg, -⟩
    refine ⟨fun n D e => ?_, fun n D v i j hij => ?_, fun n D v w hvw h => ?_⟩
    · rw [← hg, ← hg, Space.of_relabel]
    · rw [← hg, ← hg, Space.of_swap_slots n D v hij, map_neg]
    · rw [← hg, ← hg, ← hg, ← map_add, ← Space.of_ihx n D hvw h]
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨extend f h₁ h₂ h₃, extend_of f h₁ h₂ h₃, fun g hg =>
      Space.hom_ext fun n D => (hg n D).trans (extend_of f h₁ h₂ h₃ n D).symm⟩

end Extend

section Union

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, DecidableEq (L i)]

/-- The union of the classes of graphs is the class of their disjoint union. -/
theorem familyClass_cls {V : ι → Type*} [∀ i, Fintype (V i)] (D : ∀ i, Diagram (V i) (L i)) :
    familyClass R (fun i => (D i).cls R) = (familyUnion D).cls R :=
  UniTrivalent.familyClass_cls R D

/-- It is the only multilinear map with these values. -/
theorem eq_familyClass (F : MultilinearMap R (fun i => Space R (L i)) (Space R (Σ i, L i)))
    (hF : ∀ (n : ι → ℕ) (D : ∀ i, Diagram (Fin (n i)) (L i)),
      F (fun i => (D i).cls R) = (familyUnion D).cls R) : F = familyClass R := by
  refine MultilinearMap.ext_of_span_eq_top (g := fun i (D : Gen (L i)) => D.2.cls R)
    (fun i => Submodule.eq_top_iff'.2 fun x => ?_) fun D => (hF _ _).trans (familyClass_cls R _).symm
  induction x using Space.induction_on with
  | h0 => exact zero_mem _
  | hof n D => exact Submodule.subset_span ⟨⟨n, D⟩, Diagram.cls_fin n D⟩
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul r x hx => exact Submodule.smul_mem _ r hx

/-- For two classes it is the disjoint union of the library. -/
theorem familyClass_bool {V L : Bool → Type*} [∀ b, Fintype (V b)] [∀ b, DecidableEq (L b)]
    (D : ∀ b, Diagram (V b) (L b)) :
    Space.relabelLegs R (FamilyUnionSanity.boolEquiv L) (familyClass R fun b => (D b).cls R) =
      Space.union R ((D false).cls R) ((D true).cls R) := by
  have h := FamilyUnionSanity.familyUnion_bool D
  rw [JacobiDiagram.disjointUnion] at h
  rw [familyClass_cls, Space.relabelLegs_cls, Space.union_cls_cls, ← h,
    ← Diagram.cls_relabel _ (FamilyUnionSanity.boolEquiv V), Diagram.relabelLegs, Diagram.relabel,
    Diagram.map_map]
  congr 2
  ext (⟨v, k⟩ | l) <;> rfl

end Union

/-- The function that is `1` on the graphs without trivalent vertices and `0` on the others respects
the relations. -/
noncomputable def countBare (L : Type*) [DecidableEq L] : Space ℚ L →ₗ[ℚ] ℚ :=
  extend (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by simp [(Fin.pos v).ne']) (fun n _ v _ _ _ => by simp [(Fin.pos v).ne'])

/-- The value of this function at the empty diagram is `1`. -/
theorem extend_nil (h₁ h₂ h₃) :
    extend (R := ℚ) (L := Empty) (fun n _ => if n = 0 then (1 : ℚ) else 0) h₁ h₂ h₃
      (Space.of ℚ 0 (Diagram.nil _ _)) = 1 :=
  extend_of _ h₁ h₂ h₃ 0 _

/-- The union of no classes is the class of the empty diagram, which is not zero. -/
theorem familyClass_empty :
    familyClass ℚ (ι := Empty) (L := fun _ => Empty) (fun i => i.elim) ≠ 0 := by
  intro h
  have h₁ : familyClass ℚ (ι := Empty) (L := fun _ => Empty) (fun i => i.elim) =
      (familyUnion fun _ : Empty => Diagram.nil Empty Empty).cls ℚ := by
    rw [← familyClass_cls]
    exact congrArg _ (funext fun i => i.elim)
  rw [h₁, Diagram.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0))] at h
  have h₂ := congrArg (countBare _) h
  rw [countBare, extend_of, map_zero] at h₂
  exact one_ne_zero h₂

end Published2.UniTrivalent.FamilyClassSanity
