/-
Conjugacy classes up to inverse in a surface group, their lengths and small outer classes.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Setting

/-!
# Classes of elements up to inverse

An unoriented closed curve gives an element of the surface group up to conjugation and inverse.
The automorphisms act on these classes, and the length of a class is the least length of a word
for one of its elements.

## Main definitions

* `NormalSurfaces.Conjugacy.ElementClass`: elements up to conjugation and inverse.
* `NormalSurfaces.Conjugacy.classLength`: the least word length in a class.

This file contains lemmas and auxiliary definitions only.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {G : ℕ}

/-- Conjugate, or conjugate to the inverse. -/
theorem isConj_inv_iff {H : Type*} [Group H] {x y : H} : IsConj x⁻¹ y⁻¹ ↔ IsConj x y := by
  simp only [isConj_iff]
  refine exists_congr fun z => ?_
  rw [← conj_inv, inv_inj]

/-- Elements are equivalent when one is conjugate to the other or to its inverse. -/
def classSetoid (G : ℕ) : Setoid (SurfaceGroup G) where
  r x y := IsConj x y ∨ IsConj x y⁻¹
  iseqv := by
    refine ⟨fun x => .inl (IsConj.refl x), fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · rcases h with h | h
      exacts [.inl h.symm, .inr (by simpa using isConj_inv_iff.2 h.symm)]
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact .inl (h.trans h')
      · exact .inr (h.trans h')
      · exact .inr (h.trans (isConj_inv_iff.2 h'))
      · exact .inl (h.trans (by simpa using isConj_inv_iff.2 h'))

/-- Elements of the surface group up to conjugation and inverse. -/
abbrev ElementClass (G : ℕ) : Type :=
  Quotient (classSetoid G)

/-- The class of an element. -/
def elementClass (x : SurfaceGroup G) : ElementClass G :=
  Quotient.mk _ x

/-- Equal classes are those of conjugate elements or of conjugate inverses. -/
theorem elementClass_eq_iff {x y : SurfaceGroup G} :
    elementClass x = elementClass y ↔ IsConj x y ∨ IsConj x y⁻¹ :=
  @Quotient.eq _ (classSetoid G) x y

/-- Conjugates have the same class. -/
theorem elementClass_conj (z x : SurfaceGroup G) :
    elementClass (z * x * z⁻¹) = elementClass x :=
  elementClass_eq_iff.2 (.inl (isConj_iff.2 ⟨z⁻¹, by group⟩))

/-- An element and its inverse have the same class. -/
theorem elementClass_inv (x : SurfaceGroup G) : elementClass x⁻¹ = elementClass x :=
  elementClass_eq_iff.2 (.inr (IsConj.refl _))

/-- Automorphisms act on classes. -/
instance : MulAction (MulAut (SurfaceGroup G)) (ElementClass G) where
  smul φ := Quotient.map φ fun x y h => by
    rcases h with h | h
    · exact Or.inl (φ.toMonoidHom.map_isConj h)
    · refine Or.inr ?_
      rw [← map_inv]
      exact φ.toMonoidHom.map_isConj h
  one_smul q := Quotient.inductionOn q fun _ => rfl
  mul_smul _ _ q := Quotient.inductionOn q fun _ => rfl

/-- The action on the class of an element. -/
theorem smul_elementClass (φ : MulAut (SurfaceGroup G)) (x : SurfaceGroup G) :
    φ • elementClass x = elementClass (φ x) :=
  rfl

/-- An inner automorphism keeps every class. -/
theorem conj_smul (z : SurfaceGroup G) (q : ElementClass G) : MulAut.conj z • q = q :=
  Quotient.inductionOn q fun x => elementClass_conj z x

/-! ### Lengths -/

/-- Every element has a word. -/
theorem exists_hasLengthLE (x : SurfaceGroup G) : ∃ N, HasLengthLE x N := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective x
  obtain ⟨l, rfl⟩ := Quot.exists_rep w
  exact ⟨l.length, l, le_rfl, hw⟩

/-- The least length of a word for an element of the class. -/
noncomputable def classLength (q : ElementClass G) : ℕ :=
  sInf {n | ∃ x, elementClass x = q ∧ HasLengthLE x n}

/-- A class is short when one of its elements is. -/
theorem classLength_le_iff {q : ElementClass G} {N : ℕ} :
    classLength q ≤ N ↔ ∃ x, elementClass x = q ∧ HasLengthLE x N := by
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨m, hm⟩ := exists_hasLengthLE x
  obtain ⟨y, hy, hlen⟩ :=
    Nat.sInf_mem (s := {n | ∃ y, elementClass y = elementClass x ∧ HasLengthLE y n})
      ⟨m, x, rfl, hm⟩
  exact ⟨y, hy, hlen.mono h⟩

/-- A class of an element is short when some conjugate is. -/
theorem classLength_le_iff_isSmallClass {x : SurfaceGroup G} {N : ℕ} :
    classLength (elementClass x) ≤ N ↔ IsSmallClass N x := by
  refine classLength_le_iff.trans ⟨fun ⟨y, hy, hN⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · rcases elementClass_eq_iff.1 hy.symm with h | h
    · obtain ⟨z, hz⟩ := isConj_iff.1 h
      exact ⟨z, hz.symm ▸ hN⟩
    · obtain ⟨z, hz⟩ := isConj_iff.1 h
      exact ⟨z, hz.symm ▸ hN.inv⟩
  · exact ⟨_, elementClass_conj z x, hz⟩

/-- The class of a nontrivial element has positive length. -/
theorem one_le_classLength {x : SurfaceGroup G} (hx : x ≠ 1) :
    1 ≤ classLength (elementClass x) := by
  by_contra h
  obtain ⟨z, w, hw, hz⟩ := classLength_le_iff_isSmallClass.1 (Nat.le_of_lt_succ (not_le.1 h))
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), ← FreeGroup.one_eq_mk, map_one] at hz
  exact hx (by simpa using hz.symm)

/-! ### Small outer classes -/

/-- Small outer classes stay small under larger bounds. -/
theorem IsSmallOuter.mono {M N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallOuter M φ)
    (hMN : M ≤ N) : IsSmallOuter N φ :=
  h.imp fun _ h => h.mono hMN

/-- The inverse of a small outer class is small. -/
theorem IsSmallOuter.inv {N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallOuter N φ) :
    IsSmallOuter N φ⁻¹ := by
  obtain ⟨z, hz⟩ := h
  refine ⟨φ⁻¹ z⁻¹, ?_⟩
  have key : MulAut.conj (φ⁻¹ z⁻¹) * φ⁻¹ = (MulAut.conj z * φ)⁻¹ := by
    refine MulEquiv.ext fun x => ?_
    simp
  exact key ▸ hz.symm

/-- A small outer class stretches the lengths of classes by at most its bound. -/
theorem classLength_smul_le {N : ℕ} {φ : MulAut (SurfaceGroup G)} (h : IsSmallOuter N φ)
    (q : ElementClass G) : classLength (φ • q) ≤ N * classLength q := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, hx, hlen⟩ := classLength_le_iff.1 (le_refl (classLength q))
  refine classLength_le_iff.2 ⟨(MulAut.conj z * φ) x, ?_,
    (hz.apply hlen).mono (Nat.mul_comm _ _).le⟩
  rw [← smul_elementClass, mul_smul, conj_smul, hx]

end NormalSurfaces.Conjugacy
