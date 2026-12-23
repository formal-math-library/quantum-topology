import Canon.Skein.Cluster.FockGoncharov.Scheme

noncomputable section

open CategoryTheory

namespace SchemeAgreement

open AlgebraicGeometry

universe u

/-- Every family of open immersions `i_c : Z ↪ H_α = Spec ℤ[Λ_α]` with `ψ_{α,β} i_α = i_β`, the
equation read on function fields through `functionFieldPullback` (the pullback of an open
immersion at the generic point), satisfies `IsCompatibleEmbedding`. Printed form: the regular
open embeddings `i_α : X** ↪ H_α` with `ψ_{α,β} i_α = i_β`; definition compared:
`PositiveSpace.IsCompatibleEmbedding`.
See more: fock-goncharov-moduli-local-systems, §4.4, p. 57. -/
theorem isCompatibleEmbedding_of_isOpenImmersion (X : PositiveSpace.{u}) {α₀ : X.G}
    {Z : Scheme.{0}} [IsIntegral Z]
    (i : ∀ c : Σ α : X.G, α ⟶ α₀, Z ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [∀ c, IsOpenImmersion (i c)]
    (h : ∀ c d F, (i c).functionFieldPullback.hom F =
      (i d).functionFieldPullback.hom ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))) :
    X.IsCompatibleEmbedding i :=
  h

/-- The printed good Laurent polynomials against `PositiveSpace.goodLaurent`: `F` lies in
`goodLaurent α` if and only if `F` is the image of a Laurent polynomial `P` with integer
coefficients in the `T_{i,α}` (an element of `ℤ[Λ_α]`), and for every morphism `f : β ⟶ α` of the
coordinate groupoid the rational function `f^*F` is the image of a Laurent polynomial with integer
coefficients in the `T_{i,β}`. The first clause is the case `f = 𝟙 α` of the infimum that defines
`goodLaurent`, whose pullback is the identity.
See more: fock-goncharov-moduli-local-systems, §4.3, pp. 55–56. -/
theorem mem_goodLaurent_iff (X : PositiveSpace.{u}) (α : X.G)
    (F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField) :
    F ∈ X.goodLaurent α ↔
      (∃ P : AddMonoidAlgebra ℤ (X.ψ.obj α).Λ,
        algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) _
          (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) P) = F) ∧
      ∀ (β : X.G) (f : β ⟶ α), ∃ P : AddMonoidAlgebra ℤ (X.ψ.obj β).Λ,
        algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _
          (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) P) =
            (X.ψ.map f).pullback F := by
  have key : ∀ (β : X.G) (f : β ⟶ α), F ∈ ((algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _).comp
      (AddMonoidAlgebra.mapRingHom (X.ψ.obj β).Λ (Int.castRingHom ℚ))).range.comap
      (PositiveBirationalIso.pullback (X.ψ.map f)).toRingHom ↔
      ∃ P : AddMonoidAlgebra ℤ (X.ψ.obj β).Λ,
        algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _
          (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) P) =
            (X.ψ.map f).pullback F := fun β f => by
    rw [Subring.mem_comap, RingHom.mem_range]
    rfl
  have hF : F ∈ X.goodLaurent α ↔ ∀ (β : X.G) (f : β ⟶ α), ∃ P : AddMonoidAlgebra ℤ (X.ψ.obj β).Λ,
      algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _
        (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) P) =
          (X.ψ.map f).pullback F := by
    simp only [PositiveSpace.goodLaurent, Subring.mem_iInf, key]
  rw [hF]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨P, hP⟩ := h α (𝟙 α)
  rw [X.ψ.map_id] at hP
  exact ⟨P, hP⟩

/-- The printed good Laurent polynomials are carried from chart `α'` to chart `α` by `g^*`, for
`g : α ⟶ α'` of the coordinate groupoid: if `F` lies in `goodLaurent α'`, then the rational function
`g^*F` (`PositiveBirationalIso.pullback` of `ψ_g`) lies in `goodLaurent α`; definition compared:
`PositiveSpace.goodLaurent`.
See more: fock-goncharov-moduli-local-systems, §4.3, pp. 55–56. -/
theorem pullback_mem_goodLaurent (X : PositiveSpace.{u}) {α α' : X.G} (g : α ⟶ α')
    {F : (torusScheme ℚ (X.ψ.obj α').Λ).functionField} (hF : F ∈ X.goodLaurent α') :
    (X.ψ.map g).pullback F ∈ X.goodLaurent α := by
  simp only [PositiveSpace.goodLaurent, Subring.mem_iInf, Subring.mem_comap] at hF ⊢
  intro β f
  have hf := hF β (f ≫ g)
  rw [X.ψ.map_comp] at hf
  exact hf

/-- The printed ring `L(X)` of good Laurent polynomials is the same at any two charts joined by a
morphism (at all charts only where the coordinate groupoid is connected): for `g : α ⟶ α'` of the
coordinate groupoid, the image of `goodLaurent α'` under `g^* : ℚ(H_α') ≃ ℚ(H_α)`
(`PositiveBirationalIso.pullback` of `ψ_g`) is `goodLaurent α`; definition compared:
`PositiveSpace.goodLaurent`.
See more: fock-goncharov-moduli-local-systems, §4.3, pp. 55–56. -/
theorem map_pullback_goodLaurent (X : PositiveSpace.{u}) {α α' : X.G} (g : α ⟶ α') :
    (X.goodLaurent α').map (X.ψ.map g).pullback.toRingHom = X.goodLaurent α := by
  refine le_antisymm ?_ fun G hG => ?_
  · rintro _ ⟨F, hF, rfl⟩
    exact pullback_mem_goodLaurent X g hF
  · refine ⟨(X.ψ.map (Groupoid.inv g)).pullback G,
      pullback_mem_goodLaurent X (Groupoid.inv g) hG, ?_⟩
    have h := congrArg (fun φ : X.ψ.obj α ⟶ X.ψ.obj α => φ.pullback G)
      ((X.ψ.map_comp g (Groupoid.inv g)).symm.trans
        ((congrArg X.ψ.map (Groupoid.comp_inv g)).trans (X.ψ.map_id α)))
    exact h

/-- The printed ring `L(X)` at chart `α'` and at chart `α` are isomorphic through the pullback:
for `g : α ⟶ α'` of the coordinate groupoid, `g^* : ℚ(H_α') ≃ ℚ(H_α)` restricts to a ring
isomorphism `goodLaurent α' ≃+* goodLaurent α`; definition compared:
`PositiveSpace.goodLaurent`.
See more: fock-goncharov-moduli-local-systems, §4.3, pp. 55–56. -/
theorem exists_goodLaurent_ringEquiv (X : PositiveSpace.{u}) {α α' : X.G} (g : α ⟶ α') :
    ∃ e : X.goodLaurent α' ≃+* X.goodLaurent α, ∀ F : X.goodLaurent α',
      (e F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField) = (X.ψ.map g).pullback F :=
  ⟨((X.ψ.map g).pullback.subringMap (s := X.goodLaurent α')).trans
      (RingEquiv.subringCongr (map_pullback_goodLaurent X g)), fun _ => rfl⟩

end SchemeAgreement
