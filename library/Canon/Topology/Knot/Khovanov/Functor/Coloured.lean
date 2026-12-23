import Canon.Lemmas.QuantumSl2.Fundamental
import Canon.Topology.Knot.Khovanov.Functor.Quantum

/-!
# The Reshetikhin–Turaev functor of quantum `sl₂` on oriented tangles

Let `s` be a unit of a field and `q = -s ^ 2`, and let `V` be the two-dimensional module of
quantum `sl₂` at the parameter `s ^ 2 = -q`. With this sign a loop is worth `q + q⁻¹`, so that
`q` is the variable of Khovanov's Jones polynomial. A cup goes to the invariant vector
`v₁ ⊗ v₀ - s² v₀ ⊗ v₁`, a cap to the invariant form with `v₀ ⊗ v₁ ↦ 1`, and the positive and
negative crossing to the inverse braiding and the braiding, scaled by `-s ^ 3` and `-s⁻³` to
cancel the twist.

## Main definitions

* `QuantumSl2.stdCup`, `QuantumSl2.stdCap`, `QuantumSl2.stdCrossingPos`,
  `QuantumSl2.stdCrossingNeg`: the values on the elementary tangles.
* `QuantumSl2.ReshetikhinTuraevFunctor`: the functor taking these values.
-/

noncomputable section

namespace QuantumSl2

open CategoryTheory MonoidalCategory BraidRep WeightModuleB

universe u

variable {k : Type u} [Field k]

/-- The tensor square of the standard module as its second tensor power `V ⊗ (V ⊗ 1)`. -/
def stdSq (q : kˣ) : tensorPow (stdModule q) 2 ≅ stdModule q ⊗ stdModule q :=
  whiskerLeftIso (stdModule q) (ρ_ (stdModule q))

/-- The isomorphism `V^{⊗a} ⊗ V^{⊗b} ≅ V^{⊗(a + b)}`, the first factor on the left. -/
def stdPowAdd (q : kˣ) (a b : ℕ) :
    tensorPow (stdModule q) a ⊗ tensorPow (stdModule q) b ≅ tensorPow (stdModule q) (a + b) :=
  tensorPowAdd (stdModule q) a b ≪≫ eqToIso (congrArg (tensorPow (stdModule q)) (add_comm b a))

/-- The value of a cup: the invariant vector `v₁ ⊗ v₀ - s² v₀ ⊗ v₁`. -/
def stdCup (s : kˣ) : tensorPow (stdModule (s ^ 2)) 0 ⟶ tensorPow (stdModule (s ^ 2)) 2 :=
  (-coev (s ^ 2)) ≫ (stdSq (s ^ 2)).inv

/-- The value of a cap: the invariant form with `v₀ ⊗ v₁ ↦ 1` and `v₁ ⊗ v₀ ↦ -s⁻²`. -/
def stdCap (s : kˣ) : tensorPow (stdModule (s ^ 2)) 2 ⟶ tensorPow (stdModule (s ^ 2)) 0 :=
  (stdSq (s ^ 2)).hom ≫ ev (s ^ 2)

/-- The value of the positive crossing: `-s³` times the inverse of the braiding of `V ⊗ V`. -/
def stdCrossingPos (s : kˣ) :
    tensorPow (stdModule (s ^ 2)) 2 ⟶ tensorPow (stdModule (s ^ 2)) 2 :=
  (stdSq (s ^ 2)).hom ≫ ((-(s : k) ^ 3) • (⟨braidingInvMatrix _ _,
    braidingInvMatrix_mem _ _ isRestricted_stdModule isRestricted_stdModule⟩ :
      stdModule (s ^ 2) ⊗ stdModule (s ^ 2) ⟶ stdModule (s ^ 2) ⊗ stdModule (s ^ 2))) ≫
    (stdSq (s ^ 2)).inv

/-- The value of the negative crossing: `-s⁻³` times the braiding of `V ⊗ V`. -/
def stdCrossingNeg (s : kˣ) :
    tensorPow (stdModule (s ^ 2)) 2 ⟶ tensorPow (stdModule (s ^ 2)) 2 :=
  (stdSq (s ^ 2)).hom ≫ ((-((s⁻¹ : kˣ) : k) ^ 3) • (⟨braidingMatrix _ _,
    braidingMatrix_mem _ _ isRestricted_stdModule isRestricted_stdModule⟩ :
      stdModule (s ^ 2) ⊗ stdModule (s ^ 2) ⟶ stdModule (s ^ 2) ⊗ stdModule (s ^ 2))) ≫
    (stdSq (s ^ 2)).inv

/-- The Reshetikhin–Turaev functor `J` for tangles coloured by the standard module `V` of quantum
`sl₂`: a morphism of modules `V^{⊗a} → V^{⊗b}` for every isotopy class of oriented tangles with
`a` bottom and `b` top ends, which takes stacking to composition, vertical strands to the
identity, juxtaposition to the tensor product, cups and caps of either orientation to the
coevaluation and the evaluation of the self-dual `V`, and the two upward crossings to the
R-matrix and its inverse, scaled to be independent of framing.

See more: khovanov-functor-valued-tangles p.1
See more: khovanov-functor-valued-tangles p.2
See more: khovanov-functor-valued-tangles p.1
See more: khovanov-functor-valued-tangles p.2
Convention: `q = -s²` is the Jones variable and `V` is the module of quantum `sl₂` at `s²`, so a loop is worth `q + q⁻¹`; a morphism `V^{⊗a} → V^{⊗b}` commutes with `E`, `F` and `K`; a top or bottom end that points down carries `V` too, `V*` being identified with `V` by the cap. -/
structure ReshetikhinTuraevFunctor (s : kˣ) where
  /-- The map of a tangle. -/
  map : ∀ {a b : ℕ}, Khovanov.Tangle a b →
    (tensorPow (stdModule (s ^ 2)) a ⟶ tensorPow (stdModule (s ^ 2)) b)
  /-- Stacking goes to composition. -/
  map_comp {a b c : ℕ} {X Y Z : TangleSkeleton} (hX : X.bottom = a ∧ X.top = b)
    (hY : Y.bottom = b ∧ Y.top = c) (hZ : Z.bottom = a ∧ Z.top = c) (f : Tangle X)
    (g : Tangle Y) (h : Tangle Z) :
    g.IsStack f h → map (.mk hZ h) = map (.mk hX f) ≫ map (.mk hY g)
  /-- Vertical strands, with any orientations, go to the identity. -/
  map_id {a : ℕ} {X : TangleSkeleton} (hX : X.bottom = a ∧ X.top = a) (f : Tangle X) :
    f.image = Khovanov.Tangle.vert f.bottomX f.height → map (.mk hX f) = 𝟙 _
  /-- A cup of either orientation goes to the coevaluation. -/
  map_cup {X : TangleSkeleton} (hX : X.bottom = 0 ∧ X.top = 2) (f : Tangle X) :
    f.image = Khovanov.Tangle.cup.image → map (.mk hX f) = stdCup s
  /-- A cap of either orientation goes to the evaluation. -/
  map_cap {X : TangleSkeleton} (hX : X.bottom = 2 ∧ X.top = 0) (f : Tangle X) :
    f.image = Khovanov.Tangle.cap.image → map (.mk hX f) = stdCap s
  /-- The positive crossing goes to the rescaled inverse braiding. -/
  map_crossingPos : map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingPos) = stdCrossingPos s
  /-- The negative crossing goes to the rescaled braiding. -/
  map_crossingNeg : map (.mk ⟨rfl, rfl⟩ Khovanov.Tangle.crossingNeg) = stdCrossingNeg s
  /-- Juxtaposition goes to the tensor product of maps. -/
  map_juxt {a b a' b' : ℕ} {X Y Z : TangleSkeleton} (hX : X.bottom = a ∧ X.top = b)
    (hY : Y.bottom = a' ∧ Y.top = b') (hZ : Z.bottom = a + a' ∧ Z.top = b + b') (f : Tangle X)
    (g : Tangle Y) (h : Tangle Z) :
    Khovanov.Tangle.IsJuxt f g h → map (.mk hZ h) =
      (stdPowAdd (s ^ 2) a a').inv ≫ (map (.mk hX f) ⊗ₘ map (.mk hY g)) ≫
        (stdPowAdd (s ^ 2) b b').hom

end QuantumSl2
