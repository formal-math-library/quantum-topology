import Canon.Published2.GammaTensor

/-!
# Tensor products of three objects in a symmetric monoidal Segal space

In a symmetric monoidal n-fold Segal space `A` an object of `A⟨3⟩` has three factors `a`, `b`, `c`.
It exhibits one object both as a tensor product of `a ⊗ b` with `c` and as one of `a` with `b ⊗ c`.

## Main definitions

* `Published2.GammaTensor.TripleWitness hA a b c ab bc abc`: the ways in which `abc` is a tensor
  product of `a`, `b` and `c`.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace Published2.GammaTensor

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)

/-- The ways in which an object `abc` of a symmetric monoidal n-fold Segal space `A` is a **tensor
product of three objects** `a`, `b` and `c`, while `ab` is one of `a` and `b`, and `bc` one of `b`
and `c`: an object of `A⟨3⟩` with isomorphisms, in the homotopy category, from its images under the
maps to `⟨1⟩` to these objects. Each map sends the factors of one object to `1` and the others to
`0`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: stated for symmetric monoidal (n+1)-fold Segal spaces, n = 0 being the source's case; for positive n the homotopy category is that of the first direction. -/
structure TripleWitness (a b c ab bc abc : (A.obj (1 : ℕ)).Obj) where
  /-- The object of `A⟨3⟩`. -/
  triple : (A.obj (3 : ℕ)).Obj
  /-- Its first factor is isomorphic to `a`. -/
  one : ImageIso hA (SegalGamma.segalMorphism 3 0) triple a
  /-- Its second factor is isomorphic to `b`. -/
  two : ImageIso hA (SegalGamma.segalMorphism 3 1) triple b
  /-- Its third factor is isomorphic to `c`. -/
  three : ImageIso hA (SegalGamma.segalMorphism 3 2) triple c
  /-- The product of the first two factors is isomorphic to `ab`. -/
  foldFirst : ImageIso hA (SegalGamma.ofFun ![1, 1, 0]) triple ab
  /-- The product of the last two factors is isomorphic to `bc`. -/
  foldLast : ImageIso hA (SegalGamma.ofFun ![0, 1, 1]) triple bc
  /-- The product of all factors is isomorphic to `abc`. -/
  fold : ImageIso hA (SegalGamma.ofFun ![1, 1, 1]) triple abc

end Published2.GammaTensor
