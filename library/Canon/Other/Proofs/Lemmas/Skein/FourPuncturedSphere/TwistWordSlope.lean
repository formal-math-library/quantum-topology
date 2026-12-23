import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatTwistWord
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.SlopeOperators

/-!
# The slope of the curve of a twist word

If the half twists of the two bands take the base triangle to reached triangles and change the
forms by shears of opposite sign, then the image of a base curve under the word of half twists of
a continued fraction heads a reached triangle, and the square of the second entry of its slope is
that of the denominator of the fraction.

## Main results

* `Canon.Skein.FourPuncturedSphere.exists_reaches_wordMap`
-/

noncomputable section

namespace Canon.Skein.FourPuncturedSphere

open PlatModel (bandPower wordBase)

/-- The shear of slopes of `k` half twists of a band: `(u, v) ↦ (u + k v, v)` for a horizontal band
and `(u, v) ↦ (u, v - k u)` for a vertical one, on the forms `(u ^ 2, u v, v ^ 2)`. -/
def shearForm (h : Bool) (k : ℤ) : (ℤ × ℤ × ℤ) →+ ℤ × ℤ × ℤ where
  toFun f := if h then (f.1 + 2 * k * f.2.1 + k ^ 2 * f.2.2, f.2.1 + k * f.2.2, f.2.2)
    else (f.1, f.2.1 - k * f.1, f.2.2 - 2 * k * f.2.1 + k ^ 2 * f.1)
  map_zero' := by cases h <;> simp
  map_add' f g := by cases h <;> simp <;> (repeat' constructor) <;> ring

lemma shearForm_shearForm (h : Bool) (j k : ℤ) (f : ℤ × ℤ × ℤ) :
    shearForm h j (shearForm h k f) = shearForm h (j + k) f := by
  cases h <;> simp [shearForm] <;> (repeat' constructor) <;> ring

lemma shearForm_zero (h : Bool) (f : ℤ × ℤ × ℤ) : shearForm h 0 f = f := by
  cases h <;> simp [shearForm]

/-- The form of a slope. -/
def slopeForm (v : ℤ × ℤ) : ℤ × ℤ × ℤ := (v.1 ^ 2, v.1 * v.2, v.2 ^ 2)

variable {R : Type*} [CommRing R] {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜] (φ : Bool → ℤ → 𝒜 →ₐ[R] 𝒜)

/-- The composite of the twists of a continued fraction, the innermost band first. -/
def wordMap : Bool → List ℤ → 𝒜 →ₐ[R] 𝒜
  | _, [] => AlgHom.id R 𝒜
  | h, a :: l => (φ h (bandPower h a)).comp (wordMap (!h) l)

/-- The slope of the image of the base curve, for shears of sign `σ`. -/
def wordSlope (σ : ℤ) (h : Bool) (l : List ℤ) : ℤ × ℤ :=
  if h then (-σ * (continuedFractionPair l).1, (continuedFractionPair l).2)
  else (-σ * (continuedFractionPair l).2, (continuedFractionPair l).1)

variable {φ} {q : Rˣ} {T₀ : SlopeTriangle 𝒜} {σ : ℤ}

/-- All multiples of a twist take reached triangles to reached ones. -/
lemma reaches_map_twist (hadd : ∀ h j k x, φ h (j + k) x = φ h j (φ h k x))
    (h0 : ∀ h x, φ h 0 x = x)
    (hstep : ∀ h k, (k = 1 ∨ k = -1) →
      Reaches q T₀ (T₀.map (φ h k) (shearForm h (σ * k))))
    (h : Bool) (k : ℤ) {T : SlopeTriangle 𝒜} (hT : Reaches q T₀ T) :
    Reaches q T₀ (T.map (φ h k) (shearForm h (σ * k))) := by
  have hmap : ∀ (j k : ℤ) (T : SlopeTriangle 𝒜),
      T.map (φ h (j + k)) (shearForm h (σ * (j + k))) =
        (T.map (φ h k) (shearForm h (σ * k))).map (φ h j) (shearForm h (σ * j)) := by
    intro j k T
    simp [SlopeTriangle.map, SlopeVertex.map, hadd, shearForm_shearForm, mul_add]
  induction k using Int.induction_on generalizing T with
  | zero => simpa [SlopeTriangle.map, SlopeVertex.map, h0, shearForm_zero] using hT
  | succ n ih =>
    rw [add_comm, hmap]
    exact (hstep h 1 (.inl rfl)).trans ((ih hT).map (φ h 1) _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, hmap]
    exact (hstep h (-1) (.inr rfl)).trans ((ih hT).map (φ h (-1)) _)

/-- The image of a base curve under a twist word heads a reached triangle of known slope. -/
theorem exists_reaches_wordMap (hσ : σ * σ = 1)
    (hadd : ∀ h j k x, φ h (j + k) x = φ h j (φ h k x)) (h0 : ∀ h x, φ h 0 x = x)
    (hstep : ∀ h k, (k = 1 ∨ k = -1) →
      Reaches q T₀ (T₀.map (φ h k) (shearForm h (σ * k))))
    (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1)) :
    ∀ (h : Bool) (l : List ℤ), ∃ T, Reaches q T₀ T ∧
      T.1.elem = wordMap φ h l (if wordBase h l then T₀.1.elem else T₀.2.1.elem) ∧
      T.1.form = slopeForm (wordSlope σ h l)
  | true, [] => ⟨T₀, .refl, rfl, by simp [hform₀, slopeForm, wordSlope, continuedFractionPair,
      sq, hσ]⟩
  | false, [] => ⟨T₀.rotate, .rotate .refl, rfl, by
      simp [SlopeTriangle.rotate, hform₁, slopeForm, wordSlope, continuedFractionPair]⟩
  | h, a :: l => by
    obtain ⟨T, hT, he, hf⟩ := exists_reaches_wordMap hσ hadd h0 hstep hform₀ hform₁ (!h) l
    refine ⟨_, reaches_map_twist hadd h0 hstep h (bandPower h a) hT, ?_, ?_⟩
    · exact congrArg (φ h (bandPower h a)) he
    · show shearForm h _ T.1.form = _
      rw [hf]
      cases h <;> simp [shearForm, slopeForm, wordSlope, continuedFractionPair, bandPower] <;>
        (repeat' constructor) <;>
        grind

end Canon.Skein.FourPuncturedSphere

end
