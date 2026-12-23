/-
The homomorphisms between the oriented bordism groups of spaces and of manifolds.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Bordism.BordismGroup

/-!
# Maps between oriented bordism groups

The oriented bordism group `Ω_d(X)` of a space `X` is made of the classes of closed oriented
manifolds of dimension `d` with a continuous map to `X`.  It is functorial in `X`: a continuous map
`X → Y` is composed with the maps to `X`.  Forgetting the map to `X` altogether gives the class of
the manifold in the oriented bordism group `Ω_d`; for a space with a single point nothing is
forgotten, and the two groups are isomorphic.

## Main definitions

* `Published3.singularBordismMap φ d`: the homomorphism `Ω_d(X) → Ω_d(Y)` induced by `φ : X → Y`.
* `Published3.singularBordismForget X d`: the homomorphism `Ω_d(X) → Ω_d` that forgets the maps
  to `X`.
* `Published3.singularBordismPoint X d`: the isomorphism `Ω_d(X) ≃ Ω_d` for a one-point space `X`.
-/

noncomputable section

namespace Published3

open BordismB

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The **homomorphism induced by a continuous map** `φ : X → Y` on the oriented bordism groups of
dimension `d`, `φ_* : Ω_d(X) → Ω_d(Y)`: the class of a closed oriented manifold `M` with a map
`f : M → X` goes to the class of `M` with the map `φ ∘ f`.

See more: standard textbooks -/
def singularBordismMap (φ : C(X, Y)) (d : ℕ) :
    SingularBordismGroup X d →+ SingularBordismGroup Y d where
  toFun := Quotient.map (fun a => ⟨a.1, φ.comp a.2⟩) fun _ _ ⟨W, F, hf, hg⟩ =>
    ⟨W, φ.comp F, fun x => congrArg φ (hf x), fun y => congrArg φ (hg y)⟩
  map_zero' := congrArg (Quotient.mk _) <|
    congrArg (Sigma.mk _) (ContinuousMap.ext fun x => isEmptyElim x)
  map_add' := by
    rintro ⟨M, f⟩ ⟨N, g⟩
    refine congrArg (Quotient.mk _) (congrArg (Sigma.mk _) (ContinuousMap.ext ?_))
    rintro (x | x) <;> rfl

variable (X)

/-- The **forgetful homomorphism** `Ω_d(X) → Ω_d` from the oriented bordism group of the space `X`
to the oriented bordism group of manifolds: the class of a closed oriented manifold `M` with a map
`M → X` goes to the class of `M`.

See more: standard textbooks -/
def singularBordismForget (d : ℕ) : SingularBordismGroup X d →+ BordismGroup d where
  toFun := Quotient.lift (fun a => BordismGroup.mk a.1) fun _ _ ⟨W, _⟩ =>
    BordismGroup.mk_eq_mk ⟨W⟩
  map_zero' := BordismGroup.mk_empty d
  map_add' := by
    rintro ⟨M, f⟩ ⟨N, g⟩
    exact BordismGroup.mk_sum M N

/-- A closed oriented manifold has only one map to a space with a single point, so nothing is lost
when the maps are forgotten. -/
theorem bijective_singularBordismForget [Unique X] (d : ℕ) :
    Function.Bijective (singularBordismForget X d) := by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨M, f⟩ ⟨N, g⟩ h
    obtain ⟨W⟩ := BordismGroup.mk_eq_mk_iff.1 h
    exact Quotient.sound ⟨W, ContinuousMap.const _ default, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩
  · obtain ⟨M, rfl⟩ := BordismGroup.exists_eq_mk y
    exact ⟨SingularBordismGroup.mk (ContinuousMap.const M.carrier default), rfl⟩

/-- The **isomorphism** `Ω_d(X) ≃ Ω_d` for a space `X` with a single point: forgetting the maps to
`X` identifies the oriented bordism group of `X` with the oriented bordism group of manifolds.

See more: standard textbooks -/
def singularBordismPoint [Unique X] (d : ℕ) : SingularBordismGroup X d ≃+ BordismGroup d :=
  AddEquiv.ofBijective (singularBordismForget X d) (bijective_singularBordismForget X d)

end Published3
