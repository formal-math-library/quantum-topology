import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureStructural

/-!
# Lifts with signature zero

A class of bordisms with corners lifts with all signatures zero. The lift of an isomorphism is
one when a diffeomorphism that matches the Lagrangians gives it.
-/

open CategoryTheory

noncomputable section

namespace Canon

namespace SignatureBordism

open SignatureCornerBordism

variable {X Y : ClosedOrientedManifold 1} {A B : SignatureBordism X Y}

/-- The class with all signatures zero over a class of bordisms with corners. -/
def zeroHom (η : A.bordism ⟶ B.bordism) : A ⟶ B :=
  Quotient.map (fun M : CornerBordism A.bordism B.bordism ↦ (⟨M, 0⟩ : SignatureCornerBordism A B))
    (fun _ _ (h : CornerBordism.IsEquivalent _ _) ↦
      h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun _ ↦ rfl⟩) η

theorem forgetHom_zeroHom (η : A.bordism ⟶ B.bordism) : forgetHom (zeroHom η) = η :=
  Quotient.inductionOn η fun _ ↦ rfl

/-- An isomorphism of bordisms that is the class of a diffeomorphism matching the Lagrangians,
lifted with signature zero. -/
def zeroIso (e : A.bordism ≅ B.bordism)
    (h : ∃ φ, MatchesLagrangians A B φ ∧ φ.toCategoryIso = e) : A ≅ B where
  hom := zeroHom e.hom
  inv := zeroHom e.inv
  hom_inv_id := by
    obtain ⟨φ, h, rfl⟩ := h
    exact (isoOfDiffeomorph φ h).hom_inv_id
  inv_hom_id := by
    obtain ⟨φ, h, rfl⟩ := h
    exact (isoOfDiffeomorph φ h).inv_hom_id

theorem zeroIso_eq {e : A.bordism ≅ B.bordism}
    (h : ∃ φ, MatchesLagrangians A B φ ∧ φ.toCategoryIso = e) {φ : Bordism.Iso A.bordism B.bordism}
    (hφ : MatchesLagrangians A B φ) (he : φ.toCategoryIso = e) :
    zeroIso e h = isoOfDiffeomorph φ hφ := by
  subst he
  exact CategoryTheory.Iso.ext rfl

end SignatureBordism

namespace SignatureBordismBicategory.IsStructural

open SignatureBordism SignatureCornerBordism

variable {X Y : SignatureBordismBicategory} {f g : X ⟶ Y}

/-- A lift with signature zero of the class of a diffeomorphism is structural. -/
theorem zeroIso (e : f.bordism ≅ g.bordism)
    (h : ∃ φ, MatchesLagrangians f g φ ∧ φ.toCategoryIso = e) :
    IsStructural (f := f) (g := g) (SignatureBordism.zeroIso e h).hom := by
  obtain ⟨φ, h, rfl⟩ := h
  exact ⟨φ, h, rfl⟩

end SignatureBordismBicategory.IsStructural

end Canon

end
