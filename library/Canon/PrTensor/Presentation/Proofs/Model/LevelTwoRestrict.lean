import Canon.PrTensor.Presentation.Proofs.Model.LevelTwo
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition

/-!
# Restrictions of the diagram of a product of collages

Restricting the two-point diagram of a product along a map of points gives, by definition, the
diagram of the restricted product; restricting it to one colour gives that colour's collage with
canonical unit data.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/



noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Collage k P}
  (Φ : CollageProduct A B C)

namespace UnitVect

/-- The colour that a colour of one point has when the point has a given colour. -/
def colourAt (c : Option TwoPart) : Bool → Option TwoPart
  | false => none
  | true => c

variable (f : Q →o P)

/-- The collage of a colour of two points restricts to that of the restricted collages. -/
theorem twoCollage_restrict (c : Option TwoPart) :
    (twoCollage A B C c).restrict f =
      twoCollage (A.restrict f) (B.restrict f) (C.restrict f) c := by
  obtain _ | _ | _ | _ := c <;> rfl

/-- The product of a splitting restricts to that of the restricted product. -/
theorem twoProd_restrict {t u w' : Option TwoPart} (p : TwoSplit t u w') :
    HEq ((twoProd Φ p).restrict f) (twoProd (Φ.restrict f) p) := by
  cases p with
  | left => obtain _ | _ | _ | _ := u <;> rfl
  | right p => cases p <;> rfl
  | pair => rfl
  | swap => rfl

/-- The unit of the empty colour restricts to itself. -/
theorem twoOne_restrict {c : Option TwoPart} (hc : c = none) :
    HEq ((twoOne A B C hc).restrict f)
      (twoOne (A.restrict f) (B.restrict f) (C.restrict f) hc) := by
  subst hc
  rfl

variable {t u v tu uv w' : Option TwoPart} {i j : Q} (h : i ≤ j)

/-- Associativity restricts to that of the restricted product. -/
theorem twoα_restrict (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w') (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w') :
    HEq (twoα Φ p₁ p₂ p₃ p₄ (f.monotone h)) (twoα (Φ.restrict f) p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · obtain _ | _ | _ | _ := v <;> rfl
  all_goals first
    | rfl
    | (rename TwoPart => p; cases p <;> rfl)

/-- Symmetry restricts to that of the restricted product. -/
theorem twoσ_restrict (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') :
    HEq (twoσ Φ p₁ p₂ (f.monotone h)) (twoσ (Φ.restrict f) p₁ p₂ h) := by
  cases p₁ <;> cases p₂
  all_goals first
    | rfl
    | (rename TwoPart => p; cases p <;> rfl)

/-- The unit isomorphism restricts to that of the restricted product. -/
theorem twoυ_restrict (ht : t = none) (p : TwoSplit t u u) :
    HEq (twoυ Φ ht p (f.monotone h)) (twoυ (Φ.restrict f) ht p h) := by
  cases p with
  | left => obtain _ | _ | _ | _ := u <;> rfl

variable {i' j' : P} (h' : i' ≤ j') {b₁ b₂ b₃ b₁₂ b₂₃ b : Bool} {c : Option TwoPart}

/-- On one colour the products are those of its collage. -/
theorem twoProd_colourAt (q : TwoSplit t u w') (p : ColourSplit b₁ b₂ b)
    (ht : t = colourAt c b₁) (hu : u = colourAt c b₂) (hw : w' = colourAt c b) :
    HEq (twoProd Φ q) (colourProd (twoCollage A B C c) p) := by
  subst ht hu hw
  cases p with
  | left =>
    obtain rfl : q = .left _ := Subsingleton.elim _ _
    cases b₂
    · rfl
    · obtain _ | p := c
      · exact colourProd_trivial (baseCollage A B C none) OrderHom.id _
      · rfl
  | right =>
    obtain _ | p := c
    · obtain rfl : q = .left _ := Subsingleton.elim _ _
      exact colourProd_trivial (baseCollage A B C none) OrderHom.id _
    · obtain rfl : q = .right p := Subsingleton.elim _ _
      rfl

/-- On one colour associativity is that of its collage. -/
theorem twoα_colourAt (q₁ : TwoSplit t u tu) (q₂ : TwoSplit tu v w') (q₃ : TwoSplit u v uv)
    (q₄ : TwoSplit t uv w') (p₁ : ColourSplit b₁ b₂ b₁₂) (p₂ : ColourSplit b₁₂ b₃ b)
    (p₃ : ColourSplit b₂ b₃ b₂₃) (p₄ : ColourSplit b₁ b₂₃ b) (ht : t = colourAt c b₁)
    (hu : u = colourAt c b₂) (hv : v = colourAt c b₃) (htu : tu = colourAt c b₁₂)
    (huv : uv = colourAt c b₂₃) (hw : w' = colourAt c b) :
    HEq (twoα Φ q₁ q₂ q₃ q₄ h') (colourα (twoCollage A B C c) p₁ p₂ p₃ p₄ h') := by
  subst ht hu hv htu huv hw
  obtain _ | p := c
  · have e : ∀ b, colourAt none b = none := by intro b; cases b <;> rfl
    revert q₁ q₂ q₃ q₄
    rw [e, e, e, e, e, e]
    intro q₁ q₂ q₃ q₄
    cases q₁; cases q₂; cases q₃; cases q₄
    exact colourα_trivial (baseCollage A B C none) OrderHom.id p₁ p₂ p₃ p₄ h'
  · cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
      first
      | (cases b₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;> cases q₄ <;> rfl)
      | (cases q₁; cases q₂; cases q₃; cases q₄; rfl)

/-- On one colour symmetry is that of its collage. -/
theorem twoσ_colourAt (q₁ : TwoSplit t u w') (q₂ : TwoSplit u t w') (p₁ : ColourSplit b₁ b₂ b)
    (p₂ : ColourSplit b₂ b₁ b) (ht : t = colourAt c b₁) (hu : u = colourAt c b₂)
    (hw : w' = colourAt c b) :
    HEq (twoσ Φ q₁ q₂ h') (colourσ (twoCollage A B C c) p₁ p₂ h') := by
  subst ht hu hw
  obtain _ | p := c
  · have e : ∀ b, colourAt none b = none := by intro b; cases b <;> rfl
    revert q₁ q₂
    rw [e, e, e]
    intro q₁ q₂
    cases q₁; cases q₂
    exact colourσ_trivial (baseCollage A B C none) OrderHom.id p₁ p₂ h'
  · cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> rfl

/-- On one colour the unit isomorphism is that of its collage. -/
theorem twoυ_colourAt (ht' : t = none) (q : TwoSplit t u u) (hb : b₁ = false)
    (p : ColourSplit b₁ b₂ b₂) (hu : u = colourAt c b₂) :
    HEq (twoυ Φ ht' q h') (colourυ (twoCollage A B C c) hb p h') := by
  subst ht' hb hu
  obtain rfl : q = .left _ := Subsingleton.elim _ _
  obtain rfl : p = .left b₂ := Subsingleton.elim _ _
  obtain _ | p := c
  · cases b₂
    · rfl
    · exact colourυ_trivial (baseCollage A B C none) OrderHom.id (e := false) rfl (.left true) h'
  · cases b₂ <;> rfl

end UnitVect

namespace LevelData

open UnitVect

/-- The diagram of a product restricts to that of the restricted product. -/
theorem pullback_id_ofProduct (f : Q →o P) :
    (ofProduct Φ).pullback (ColourMap.id 2) f = ofProduct (Φ.restrict f) :=
  ext_of_heq (fun S ↦ twoCollage_restrict f (twoColour S)) (fun _ ↦ twoProd_restrict Φ f _)
    (fun _ ↦ twoOne_restrict f _) (fun _ _ _ _ _ _ h ↦ twoα_restrict Φ f h _ _ _ _)
    (fun _ _ _ _ h ↦ twoσ_restrict Φ f h _ _) (fun _ _ _ _ h ↦ twoυ_restrict Φ f h _ _)

/-- The colours of the images of the colours of one point. -/
theorem twoColour_toFun (φ : ColourMap 1 2) (S : Fin 1 → Bool) :
    twoColour (φ.toFun S) = colourAt (twoColour (φ.toFun (fullColour 1))) (S 0) := by
  cases hS : S 0
  · exact twoColour_eq_none (φ.map_empty fun i ↦ by rwa [Subsingleton.elim i 0])
  · rw [show S = fullColour 1 from funext fun i ↦ by rw [Subsingleton.elim i 0, hS]]
    rfl

/-- The diagram of a product has canonical unit data. -/
theorem hasCanonicalUnits_ofProduct {k : Type u} [Field k] {A B C : Collage k P}
    (Φ : CollageProduct A B C) : (ofProduct Φ).HasCanonicalUnits := fun φ ↦ by
  have e := twoColour_toFun φ
  refine ext_of_heq (fun S ↦ ?_)
    (fun {T U W} s ↦ twoProd_colourAt Φ _ (ColourSplit.ofSum (s 0)) (e T) (e U) (e W)) ?_
    (fun {T U V TU UV W} h₁ h₂ h₃ h₄ _ _ h ↦ twoα_colourAt Φ h _ _ _ _ (.ofSum (h₁ 0))
      (.ofSum (h₂ 0)) (.ofSum (h₃ 0)) (.ofSum (h₄ 0)) (e T) (e U) (e V) (e TU) (e UV) (e W))
    (fun {T U W} h₁ h₂ _ _ h ↦ twoσ_colourAt Φ h _ _ (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) (e T) (e U)
      (e W))
    (fun {E S} hE h₁ _ _ h ↦ twoυ_colourAt Φ h _ _ (hE 0) (.ofSum (h₁ 0)) (e S))
  · change twoCollage A B C (twoColour (φ.toFun S)) =
      colourCollage (twoCollage A B C (twoColour (φ.toFun (fullColour 1)))) (S 0)
    rw [e S]
    generalize twoColour (φ.toFun (fullColour 1)) = c, S 0 = b
    cases b
    · rfl
    · rfl
  · intro S hS
    change HEq (twoOne A B C (twoColour_eq_none (φ.map_empty hS)))
      (colourOne (twoCollage A B C (twoColour (φ.toFun (fullColour 1)))) (hS 0))
    generalize twoColour_eq_none (φ.map_empty hS) = h₁, hS 0 = h₂
    revert h₁ h₂
    generalize twoColour (φ.toFun S) = a, S 0 = b
    rintro rfl rfl
    rfl

end LevelData

end BraidedDualizability.TensModel

end
