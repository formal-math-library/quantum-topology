import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Published2.SegalGamma.MonoidalUple

/-!
# Tests for symmetric monoidal n-uple Segal spaces
-/

namespace Published2.SegalGamma.MonoidalUpleSanity

universe u

open CategoryTheory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The symmetric monoidal n-fold Segal spaces are those with globular values. -/
theorem isSymmetricMonoidal_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} :
    IsSymmetricMonoidal A ↔ IsSymmetricMonoidalUple A ∧
      ∀ (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory),
        IsEssentiallyConstant ((freezeFunctor i k).op ⋙ A.obj m) :=
  ⟨fun h => ⟨⟨fun m => (h.1 m).1, h.2⟩, fun m => (h.1 m).2⟩,
    fun h => ⟨fun m => ⟨h.1.1 m, h.2 m⟩, h.1.2⟩⟩

/-- A commutative monoid is a symmetric monoidal n-uple Segal space with identity morphisms
only. -/
theorem isSymmetricMonoidalUple_gammaConst (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalUple ((gammaConst n).obj (AddCommMonCat.of M)) :=
  (isSymmetricMonoidal_iff.1 (isSymmetricMonoidalComplete_gammaConst n M).1).1

/-- The simplicial spaces `A⟨m⟩` placed in the second direction of a double simplicial space. -/
def verticalGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  A ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1 ⋙ sliceFunctor 0 (zeroIndex 1)).op

/-- A symmetric monoidal Segal space, placed in the second direction, is a symmetric monoidal
double Segal space. -/
theorem isSymmetricMonoidalUple_vertical {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (h : IsSymmetricMonoidal A) : IsSymmetricMonoidalUple (verticalGamma A) := by
  refine ⟨fun m i k => ?_, fun m k => h.2 m _⟩
  have hm := (h.1 m).1 0 (zeroIndex 1)
  fin_cases i
  · have : SSet.KanComplex (((A.obj m).slice 0 (zeroIndex 1)).obj (op (k 1))) := hm.1 (k 1).len
    exact (vertical_slice_zero ((A.obj m).slice 0 (zeroIndex 1)) k).symm ▸ isSegalSpace_const _
  · exact hm

/-- It has globular values only if its spaces of arrows consist of identities: the degeneracy
maps `A⟨m⟩₀ ⟶ A⟨m⟩ₗ` are weak homotopy equivalences. -/
theorem isWeakEquivalence_of_isSymmetricMonoidal_vertical
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (h : IsSymmetricMonoidal (verticalGamma A))
    (m : SegalGamma) (l : ℕ) : IsWeakEquivalence
      (((A.obj m).slice 0 (zeroIndex 1)).map ((⦋l⦌ : SimplexCategory).const ⦋0⦌ 0).op) :=
  (h.1 m).2 0 (fun _ => ⦋0⦌) fun _ => ⦋l⦌

/-- The natural numbers with their addition, as the arrows of a category with one object, are a
symmetric monoidal Segal space. Placed in the second direction it has no globular values: not all of
its arrows are identities. -/
theorem not_isSymmetricMonoidal_vertical_nat :
    ¬ IsSymmetricMonoidal (verticalGamma ((barGamma 1).obj (AddCommMonCat.of ℕ))) := fun h => by
  have h₁ := isWeakEquivalence_of_isSymmetricMonoidal_vertical h (1 : ℕ) 1
  obtain ⟨x, hx⟩ := barSet.exists_apply_low_high_eq (A := ℕ)
    (m := (sliceFunctor (0 : Fin 1) (zeroIndex 1)).obj ⦋1⦌)
    (fun j => by rw [sliceFunctor_len, if_pos (Subsingleton.elim _ _)]) 1
  obtain ⟨v, hv⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h₁).2 fun _ : Fin 1 => ⟨x.1, x.2⟩
  have h₀ (p q) : (v (0 : Fin 1)).1 p q = 0 :=
    congrFun₂ (congrArg Subtype.val
      (boxSubmonoid.eq_zero_of_len_eq_zero (i := (0 : Fin 1)) rfl (v (0 : Fin 1)))) p q
  have h₂ := congrArg (fun f => f.1 (GridVertex.low _) (GridVertex.high _))
    (congrFun hv (0 : Fin 1))
  exact zero_ne_one ((h₀ _ _).symm.trans (h₂.trans hx))

/-- So there is a symmetric monoidal double Segal space that is not a 2-fold Segal space. -/
theorem exists_not_isSymmetricMonoidal : ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
    IsSymmetricMonoidalUple A ∧ ¬ IsSymmetricMonoidal A :=
  ⟨_, isSymmetricMonoidalUple_vertical (isSymmetricMonoidal_barGamma ℕ),
    not_isSymmetricMonoidal_vertical_nat⟩

/-- The constant diagram on a set is symmetric monoidal only if the set is a point: the value at
`⟨0⟩` has to be one. -/
theorem isSymmetricMonoidalUple_const_iff (n : ℕ) (S : Type u) : IsSymmetricMonoidalUple
    ((Functor.const SegalGamma).obj (const n (discrete.obj S))) ↔ Nonempty (Unique S) := by
  refine ⟨fun h => ?_, fun ⟨_⟩ => ⟨fun m => (isNFoldSegal_const n _).1, fun m k => ?_⟩⟩
  · have h₀ := (isWeakEquivalence_pi_lift_discrete_map_iff fun (_ : Fin 0) (x : S) => x).1
      (h.2 0 (op (zeroIndex n)))
    obtain ⟨x, -⟩ := h₀.2 fun i => i.elim0
    exact ⟨⟨x⟩, fun y => h₀.1 (funext fun i => i.elim0)⟩
  · exact (isWeakEquivalence_pi_lift_discrete_map_iff fun (_ : Fin m) (x : S) => x).2
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

end Published2.SegalGamma.MonoidalUpleSanity
