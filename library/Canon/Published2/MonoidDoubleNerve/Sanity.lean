import Canon.Published2.MonoidDoubleNerve
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Tests for the double nerve of a preordered monoid

When the multiplication is monotone, the `(k, l)`-simplices are the chains `x₀ ≤ … ≤ x_l` of lists
of `k` elements of the monoid.  The faces in the second direction leave out a list; in the first
direction the outer faces leave out an element and the inner ones multiply two neighbours.
-/

namespace Published2.MonoidDoubleNerveSanity

universe u

open CategoryTheory Simplicial Opposite

variable {M : Type u} [Monoid M] [Preorder M] {k l : ℕ}

/-- The `i`-th element of the list number `a` of a simplex. -/
def entry (F : (monoidDoubleNerve M).obj (op (⦋k⦌, ⦋l⦌))) (a : Fin (l + 1)) (i : Fin k) : M :=
  (F.1 a).map (homOfLE i.castSucc_le_succ)

theorem monotone_entry (F : (monoidDoubleNerve M).obj (op (⦋k⦌, ⦋l⦌))) (i : Fin k) :
    Monotone fun a => entry F a i :=
  F.2 _

/-- A simplex is determined by its elements. -/
theorem ext_entry {F G : (monoidDoubleNerve M).obj (op (⦋k⦌, ⦋l⦌))}
    (h : ∀ a i, entry F a i = entry G a i) : F = G := by
  refine Subtype.ext (funext fun a => ComposableArrows.ext (fun _ => rfl) fun i hi => ?_)
  exact (h a ⟨i, hi⟩).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- If the multiplication is monotone, every chain of inequalities between lists of `k` elements is
a simplex. -/
theorem exists_entry [MulLeftMono M] [MulRightMono M] (x : Fin (l + 1) → Fin k → M)
    (hx : Monotone x) : ∃ F : (monoidDoubleNerve M).obj (op (⦋k⦌, ⦋l⦌)), entry F = x := by
  let F (a : Fin (l + 1)) : ComposableArrows (SingleObj M) k :=
    .mkOfObjOfMapSucc (fun _ => SingleObj.star M) (x a)
  have hF (a : Fin (l + 1)) (i : Fin k) : (F a).map (homOfLE i.castSucc_le_succ) = x a i :=
    ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i i.2
  refine ⟨⟨F, fun i j => ?_⟩, funext fun a => funext (hF a)⟩
  induction j using Fin.induction with
  | zero =>
    intro f a b hab
    obtain rfl := Fin.le_zero_iff.1 (leOfHom f)
    exact (((F a).map_id 0).trans ((F b).map_id 0).symm).le
  | succ j ih =>
    intro f a b hab
    rcases (leOfHom f).eq_or_lt with rfl | h
    · exact (((F a).map_id _).trans ((F b).map_id _).symm).le
    · let g : i ⟶ j.castSucc := homOfLE (Fin.le_castSucc_iff.2 h)
      have hc (a) : (F a).map f = (x a j * (F a).map g : M) :=
        ((F a).map_comp g (homOfLE j.castSucc_le_succ)).trans (congrArg (· * _) (hF a j))
      exact (hc a).le.trans ((mul_le_mul' (hx hab j) (ih g hab)).trans (hc b).ge)

/-- The horizontal arrows are the elements of the monoid, and there is a square with top `x` and
bottom `y` exactly when `x ≤ y`. -/
theorem exists_equiv_square [MulLeftMono M] [MulRightMono M] :
    ∃ e : (monoidDoubleNerve M).obj (op (⦋1⦌, ⦋0⦌)) ≃ M, ∀ x y,
      (∃ F : (monoidDoubleNerve M).obj (op (⦋1⦌, ⦋1⦌)),
        e ((monoidDoubleNerve M).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op F) = x ∧
        e ((monoidDoubleNerve M).map (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op F) = y) ↔
      x ≤ y := by
  refine ⟨.ofBijective (fun F => entry F 0 0) ⟨fun F G h => ext_entry fun | 0, 0 => h, fun x => ?_⟩,
    fun x y => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨F, hF⟩ := exists_entry (l := 0) (k := 1) (fun _ _ => x) monotone_const
    exact ⟨F, congrFun (congrFun hF 0) 0⟩
  · rintro ⟨F, rfl, rfl⟩
    exact monotone_entry F 0 zero_le_one
  · obtain ⟨F, hF⟩ := exists_entry (l := 1) (k := 1) ![fun _ => x, fun _ => y]
      (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact fun _ => h)
    exact ⟨F, congrFun (congrFun hF 0) 0, congrFun (congrFun hF 1) 0⟩

/-- The double category has one object, and its vertical arrows are identities. -/
theorem subsingleton_zero : Subsingleton ((monoidDoubleNerve M).obj (op (⦋0⦌, ⦋l⦌))) :=
  ⟨fun _ _ => ext_entry fun _ i => i.elim0⟩

/-- The faces in the second direction leave out a list. -/
theorem entry_face_second (F : (monoidDoubleNerve M).obj (op (⦋k⦌, ⦋l + 1⦌))) (b : Fin (l + 2))
    (a : Fin (l + 1)) (i : Fin k) :
    entry ((monoidDoubleNerve M).map (Prod.mkHom (𝟙 ⦋k⦌) (SimplexCategory.δ b)).op F) a i =
      entry F (b.succAbove a) i :=
  rfl

/-- The inner face of a pair of elements is their product. -/
theorem entry_face_first (F : (monoidDoubleNerve M).obj (op (⦋2⦌, ⦋l⦌))) (a : Fin (l + 1)) :
    entry ((monoidDoubleNerve M).map (Prod.mkHom (SimplexCategory.δ 1) (𝟙 ⦋l⦌)).op F) a 0 =
      entry F a 1 * entry F a 0 :=
  (F.1 a).map_comp (homOfLE _) (homOfLE _)

end Published2.MonoidDoubleNerveSanity
