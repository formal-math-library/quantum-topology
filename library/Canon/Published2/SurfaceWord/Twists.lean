/-
Dehn twists of a bordered surface as automorphisms of its free fundamental group.
-/
import Canon.Published2.SurfaceWord.Subsurface

/-!
# Dehn twists that fix the surface word

A Dehn twist of a surface of genus `g` with one boundary circle acts on the free fundamental group
and fixes the surface word.  The twist about the curve `b i` is `Published2.SurfaceWord.twist i`;
here are the twists about the other curves of Lickorish and Humphries and about the separating
curves that cut off some consecutive handles.

The surface is oriented so that the intersection numbers `a i · b i` are `1`, and all twists are
positive: a curve that meets the curve of the twist turns to the left, so that a class `x` in
homology goes to `x + (x · c) c`.

## Main definitions

* `Published2.SurfaceWord.twistA i`: the twist about the curve `a i`.
* `Published2.SurfaceWord.twistC h`: the twist about the curve that joins two neighbouring handles.
* `Published2.SurfaceWord.boundingTwist h`: the twist about the curve round some handles.
* `Published2.SurfaceWord.humphriesTwist g n`: the generators of Humphries.
-/

noncomputable section

namespace Published2.SurfaceWord

open commutatorElement

variable {g : ℕ}

/-- The positive **Dehn twist about the curve `a i`**: it sends `b i` to `b i * (a i)⁻¹` and fixes
the other generators.

See more: standard textbooks
Convention: the intersection number `a i · b i` is `1`, and a curve that meets the curve of a positive twist turns to the left. -/
def twistA (i : Fin g) : stabilizer g :=
  ofImages a (fun k => if k = i then b k * (a k)⁻¹ else b k)
    a (fun k => if k = i then b k * a k else b k)
    (fun k => by by_cases h : k = i <;> simp [h])
    (fun k => by by_cases h : k = i <;> simp [h])
    (congrArg (fun f => (List.ofFn f).prod) (funext fun k => by
      by_cases h : k = i <;> simp [h, commutatorElement_def, mul_assoc]))

/-- The curve `c = b₀ a₀⁻¹ b₀⁻¹ a₁` that joins the two handles of a surface of genus two. -/
private abbrev c : FreeGroup (Fin 2 ⊕ Fin 2) := b 0 * (a 0)⁻¹ * (b 0)⁻¹ * a 1

/-- The positive **Dehn twist about the curve that joins the neighbouring handles** `i` and
`j = i + 1`.  The curve is `c = b i * (a i)⁻¹ * (b i)⁻¹ * a j`, and the twist sends `b i` to
`c * b i`, `a j` to `c * a j * c⁻¹`, `b j` to `b j * c⁻¹` and fixes the other generators.

See more: standard textbooks
Convention: the intersection number `a i · b i` is `1`, and a curve that meets the curve of a positive twist turns to the left. -/
def twistC {i : ℕ} (h : i + 2 ≤ g) : stabilizer g :=
  subsurface h <|
    ofImages ![a 0, c * a 1 * c⁻¹] ![c * b 0, b 1 * c⁻¹] ![a 0, c⁻¹ * a 1 * c] ![c⁻¹ * b 0, b 1 * c]
      (by simp [Fin.forall_fin_two, mul_assoc]) (by simp [Fin.forall_fin_two, mul_assoc])
      (by simp [commutatorElement_def, mul_assoc])

/-- The positive **Dehn twist about the curve round the handles** `p, …, p + k - 1`: the boundary
circle `r` of this part of the surface.  It sends every generator `x` of these handles to
`r * x * r⁻¹`, where `r` is the product of their commutators, and fixes the other generators.

For `p = 0` and `k = g` it is the twist about a curve parallel to the boundary of the surface.

See more: standard textbooks
Convention: the intersection number `a i · b i` is `1`, and a curve that meets the curve of a positive twist turns to the left. -/
def boundingTwist {p k : ℕ} (h : p + k ≤ g) : stabilizer g :=
  subsurface h ⟨MulAut.conj (SurfaceGroup.relator k), mul_inv_cancel_right _ _⟩

/-- The **generators of Humphries** of the mapping class group of a surface of genus `g` with one
boundary circle: the positive Dehn twists about the chain of curves `c₁, …, c_{2g}`, which are
`a 0`, `b 0`, the curve that joins the handles `0` and `1`, `b 1`, the curve that joins the handles
`1` and `2`, and so on up to `b (g - 1)`, and about the curve `c₀ = a 1`.

See more: bdsv-extended-3d-bordism-modular-objects p.29
Convention: the labels are those of `Surface.humphriesIndices g`; at other labels the value is `1`. -/
def humphriesTwist (g : ℕ) : ℕ → stabilizer g
  | 0 => if h : 1 < g then twistA ⟨1, h⟩ else 1
  | 1 => if h : 0 < g then twistA ⟨0, h⟩ else 1
  | n + 2 =>
    if Even n then if h : n / 2 < g then twist ⟨n / 2, h⟩ else 1
    else if h : n / 2 + 2 ≤ g then twistC h else 1

end Published2.SurfaceWord
