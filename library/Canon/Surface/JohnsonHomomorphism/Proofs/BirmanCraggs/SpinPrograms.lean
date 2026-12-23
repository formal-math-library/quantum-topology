/-
The kernel's checks of the spin words in genus three.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinData

/-!
# The checks of the spin words in genus three

Programs of tables are composed and compared by the kernel: the words give the bounding pair map,
the classes of their letters are the stated ones, and for every quadratic form some word has all
values odd.

## Main results

* `programTable_isotropicWords`, `programTable_chainWords`: the words give the bounding pair map.
* `exists_word_odd`: some word is odd for every form, an isotropic one for the forms of Arf
  invariant zero on the first handle.
-/

open StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.BirmanCraggs.GenusThree

/-- The tables of the twists, then those of their inverses. -/
def allTables : List (List (List ℕ)) := twistTables.map Prod.fst ++ twistTables.map Prod.snd

/-- The place of the inverse of a twist in the joined list. -/
def invPlace (i : ℕ) : ℕ := if i < 8 then i + 8 else i - 8

/-- The program of the inverse. -/
def invProgram (l : List ℕ) : List ℕ := (l.map invPlace).reverse

/-- The program of a letter. -/
def letterProgram (l : List ℕ × Bool) : List ℕ :=
  l.1 ++ (if l.2 then 0 else 8) :: invProgram l.1

/-- The program of a word, the first letter applied first. -/
def wordProgram (w : List (List ℕ × Bool)) : List ℕ := (w.reverse.map letterProgram).flatten

/-- The table of a program. -/
def tableOf (l : List ℕ) : List (List ℕ) := programTable 6 allTables l

/-- The class of the curve of a letter: the exponents of the image of `a 0`. -/
def classList (l : List ℕ) : List ℤ := (List.range 6).map (netExponent ((tableOf l).getD 0 []))

/-- The value of the form with the values `c` on the generators, `a` before `b`. -/
def valueAt (c : List ℕ) (v : List ℤ) : ℕ :=
  ((List.range 6).foldl (fun s i => s + (c.getD i 0 : ℤ) * v.getD i 0) 0 +
    (List.range 3).foldl (fun s i => s + v.getD i 0 * v.getD (3 + i) 0) 0 : ℤ).natAbs % 2

/-- The intersection number of two classes. -/
def meet (u v : List ℤ) : ℤ :=
  (List.range 3).foldl
    (fun s i => s + (u.getD i 0 * v.getD (3 + i) 0 - u.getD (3 + i) 0 * v.getD i 0)) 0

/-- The lists of six values zero or one. -/
def allForms : List (List ℕ) :=
  (List.range 64).map fun n => (List.range 6).map fun i => n / 2 ^ i % 2

/-- The table of the bounding pair map of genus one with pair class `b 1`. -/
def bpTable : List (List ℕ) :=
  [[0, 6, 1, 7, 2, 8, 3, 0, 2, 9, 3, 6, 0, 7, 1], [0, 6, 1, 7, 2], [4],
    [0, 6, 1, 7, 2, 8, 3, 6, 2, 9, 3, 6, 0, 7, 1], [8], [10]]

/-- The twist tables undo each other. -/
theorem comp_twistTables : ∀ p ∈ twistTables,
    comp p.1 p.2 = idTable 6 ∧ comp p.2 p.1 = idTable 6 ∧ p.1.length = 6 ∧ p.2.length = 6 := by
  decide +kernel

/-- The twist tables fix the surface word. -/
theorem subst_allTables : ∀ t ∈ allTables, subst t (surfaceWord 3) = surfaceWord 3 := by
  decide +kernel

/-- The isotropic words give the bounding pair map. -/
theorem programTable_isotropicWords :
    ∀ w ∈ isotropicWords, tableOf (wordProgram w) = bpTable := by
  decide +kernel

/-- The chain words give the bounding pair map. -/
theorem programTable_chainWords : ∀ w ∈ chainWords, tableOf (wordProgram w) = bpTable := by
  decide +kernel

/-- The classes of an isotropic word have intersection zero. -/
theorem meet_isotropicWords : ∀ w ∈ isotropicWords, ∀ a ∈ w, ∀ b ∈ w,
    meet (classList a.1) (classList b.1) = 0 := by
  decide +kernel

/-- The inverse programs of the letters undo their programs. -/
theorem comp_invProgram : ∀ w ∈ isotropicWords ++ chainWords, ∀ a ∈ w,
    comp (tableOf a.1) (tableOf (invProgram a.1)) = idTable 6 := by
  decide +kernel

/-- An isotropic word has as many positive as negative letters. -/
theorem sum_signs_isotropicWords :
    ∀ w ∈ isotropicWords, (w.map fun a => if a.2 then (1 : ℤ) else -1).sum = 0 := by
  decide +kernel

/-- Every table of values zero or one is listed. -/
theorem mem_allForms : ∀ f : Fin 6 → Fin 2, List.ofFn (fun i => (f i : ℕ)) ∈ allForms := by
  decide +kernel

/-- For every form some word has odd classes only, and an isotropic one when the form is even on
one of the first two generators or odd on the class of the pair. -/
theorem exists_word_odd : ∀ c ∈ allForms,
    (∃ w ∈ isotropicWords ++ chainWords, ∀ a ∈ w, valueAt c (classList a.1) = 1) ∧
      ((c.getD 4 0 = 1 ∨ c.getD 0 0 * c.getD 3 0 = 0) →
        ∃ w ∈ isotropicWords, ∀ a ∈ w, valueAt c (classList a.1) = 1) := by
  decide +kernel

end StableMappingClass.BirmanCraggs.GenusThree
