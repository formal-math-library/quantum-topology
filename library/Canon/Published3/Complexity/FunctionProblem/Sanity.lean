import Canon.Published3.Complexity.FunctionProblem
import Mathlib.Data.Set.Image

/-!
# Tests for the problem of computing a function
-/

namespace Published3.SearchProblem

variable {Γ Γ' : Type*}

/-- Only the function `f` itself solves the problem of computing `f`. -/
theorem isSolvedBy_ofFun {f g : List Γ → List Γ'} : (ofFun f).IsSolvedBy g ↔ g = f :=
  ⟨fun h => funext fun x => h x trivial, fun h x _ => congrFun h x⟩

/-- A function of words solves the problem of computing a function of encoded objects exactly when
it sends the code of each object to the code of the value. -/
theorem isSolvedBy_ofEncoded {α β : Type*} {enc : α → List Γ} (henc : Function.Injective enc)
    {out : β → List Γ'} {f : α → β} {g : List Γ → List Γ'} :
    (ofEncoded enc out f).IsSolvedBy g ↔ ∀ a, g (enc a) = out (f a) := by
  constructor
  · intro h a
    obtain ⟨b, hb, hg⟩ := h _ ⟨a, rfl⟩
    rw [← hg, henc hb]
  · rintro h _ ⟨a, rfl⟩
    exact ⟨a, rfl, (h a).symm⟩

/-- For words that stand for themselves the problem is that of the function. -/
theorem ofEncoded_id (f : List Γ → List Γ') : ofEncoded id id f = ofFun f := by
  have h : ∀ x y, (ofEncoded id id f).IsAnswer x y ↔ y = f x := fun x y =>
    ⟨fun ⟨a, ha, hy⟩ => by rw [← hy, ← ha]; rfl, fun h => ⟨x, rfl, h.symm⟩⟩
  unfold ofEncoded ofFun
  congr
  · exact Set.range_id
  · funext x y
    exact propext (h x y)

/-- The function that gives the empty word does not compute the identity. -/
theorem not_isSolvedBy_ofFun : ¬(ofFun (id : List Bool → List Bool)).IsSolvedBy fun _ => [] :=
  fun h => List.cons_ne_nil _ _ (h [true] trivial).symm

/-- The negation of a bit that is written as a word of one letter is found letter by letter. -/
theorem isSolvedBy_ofEncoded_not :
    (ofEncoded (fun b : Bool => [b]) (fun b : Bool => [b]) not).IsSolvedBy (List.map not) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨b, rfl, rfl⟩

/-- The identity does not find the negation of a bit. -/
theorem not_isSolvedBy_ofEncoded_not :
    ¬(ofEncoded (fun b : Bool => [b]) (fun b : Bool => [b]) not).IsSolvedBy id := by
  intro h
  obtain ⟨b, hb, hv⟩ := h [true] ⟨true, rfl⟩
  obtain rfl : b = true := by simpa using hb
  simp at hv

end Published3.SearchProblem
