import Canon.Other.Proofs.TQFT.Extended.Corresponds

/-!
# Diffeomorphic bordisms are isomorphic

A diffeomorphism of Moore bordisms which keeps the positions of the points far out sweeps out a
2-bordism, and the sweep of its inverse is an inverse of it.
-/

open Set Filter Topology CategoryTheory

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

namespace MooreBordism.Diffeo

/-- The inverse of a diffeomorphism which keeps positions far out keeps positions far out. -/
theorem exists_invFun_position (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ R, ∀ q ∈ N.toSubmanifold.carrier, R < |q.1| → (φ.invFun q).2 = q.2 := by
  obtain ⟨R, hR⟩ := hfix
  obtain ⟨R', hR'⟩ := φ.shift_invFun R
  refine ⟨R', fun q hq hq' ↦ ?_⟩
  have := hR _ (φ.isSignedMap_invFun.1 hq) ?_
  · rwa [φ.right_inv hq, eq_comm] at this
  · rcases lt_abs.1 hq' with h | h
    · exact lt_abs.2 (Or.inl ((hR' q hq).1 h).1)
    · exact lt_abs.2 (Or.inr (by linarith [((hR' q hq).2 (by linarith)).1]))

end MooreBordism.Diffeo

namespace TwoCell

/-- The sweeps of a diffeomorphism and of its inverse compose to the identity. -/
theorem comp_eq_id_of_isDiffeomorphicAlong {φ : M.Diffeo N} {S : TwoBordism M N}
    {S' : TwoBordism N M}
    (h : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S)
    (h' : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl N) φ.symm
        (TwoBordism.id N) S') :
    TwoCell.mk S ≫ TwoCell.mk S' = 𝟙 M := by
  have h₂ := ((TwoBordism.isDiffeomorphicAlong_id φ).trans h').congr (φ₁ := φ)
      (ψ₁ := φ.trans φ.symm)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨U, hU⟩ := TwoBordism.exists_isVertComp (TwoBordism.id M) (TwoBordism.id M)
  obtain ⟨V, hV⟩ := TwoBordism.exists_isVertComp S S'
  have he := (h.vcomp h₂ hU hV).isEquivalent (fun _ _ => rfl) fun p hp => φ.left_inv hp
  calc TwoCell.mk S ≫ TwoCell.mk S' = TwoCell.mk V := TwoCell.vcomp_mk hV
    _ = TwoCell.mk U := (TwoCell.mk_eq_mk_iff.2 he).symm
    _ = 𝟙 M ≫ 𝟙 M := (TwoCell.vcomp_mk hU).symm
    _ = 𝟙 M := Category.comp_id _

/-- Bordisms with a diffeomorphism keeping the positions far out are isomorphic. -/
theorem nonempty_iso_of_diffeo (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    Nonempty (M ≅ N) := by
  obtain ⟨S, hS⟩ := TwoBordism.exists_isDiffeomorphicAlong φ hfix
  obtain ⟨S', hS'⟩ := TwoBordism.exists_isDiffeomorphicAlong φ.symm (φ.exists_invFun_position hfix)
  exact ⟨{ hom := TwoCell.mk S, inv := TwoCell.mk S'
           hom_inv_id := comp_eq_id_of_isDiffeomorphicAlong hS hS'
           inv_hom_id := comp_eq_id_of_isDiffeomorphicAlong hS' (φ := φ.symm) hS }⟩

end TwoCell

end Canon
