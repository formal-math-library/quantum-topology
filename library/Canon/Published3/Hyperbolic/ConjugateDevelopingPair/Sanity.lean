import Canon.Published3.Hyperbolic.ConjugateDevelopingPair
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Links3.Hyperbolic.DevelopingTransport

/-!
# Tests of the change of a developing map by an isometry

* the isometries act on the developing pairs of a manifold;
* two developing pairs of one hyperbolic structure differ by exactly one isometry;
* completeness does not change, and a Möbius transformation conjugates the holonomy;
* for a complete manifold `H³/Γ` the developing map becomes the isometry and the holonomy group its
  conjugate; a value, and a pair that changes.
-/

namespace Published3.ConjugateDevelopingPairSanity

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- Two developing pairs are equal when their charts, developing maps and holonomies are. -/
theorem ext_pair {P Q : DevelopingPair e} (ha : P.atlas = Q.atlas) (hd : P.dev = Q.dev)
    (hh : P.hol = Q.hol) : P = Q := by
  rcases P with ⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _⟩
  rcases Q with ⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _⟩
  simp only at ha hd hh
  subst ha hd hh
  rfl

/-- Property. The isometry `1` changes nothing. -/
theorem conjugateDevelopingPair_one (P : DevelopingPair e) : conjugateDevelopingPair 1 P = P :=
  ext_pair rfl rfl (by ext; simp [conjugateDevelopingPair])

/-- Property. Changing by `k` and then by `g` is changing by `g * k`. -/
theorem conjugateDevelopingPair_mul (g k : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (P : DevelopingPair e) :
    conjugateDevelopingPair (g * k) P = conjugateDevelopingPair g (conjugateDevelopingPair k P) :=
  ext_pair rfl rfl (by ext; simp [conjugateDevelopingPair])

/-- Property. Two developing pairs of one hyperbolic structure differ by exactly one isometry of
hyperbolic space. -/
theorem existsUnique_eq_conjugateDevelopingPair {P Q : DevelopingPair e} (h : P.atlas = Q.atlas) :
    ∃! g, Q = conjugateDevelopingPair g P := by
  have := P.simplyConnectedSpace
  have hloc := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
  obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq hloc P.exists_mem_atlas P.dev_eventuallyEq
    (h ▸ Q.dev_eventuallyEq)
  refine ⟨g, ext_pair h.symm (funext hg) (MonoidHom.ext fun γ => ?_), fun k hk => ?_⟩
  · refine eq_of_forall_apply_dev_eq hloc Q.exists_mem_atlas Q.dev_eventuallyEq fun p => ?_
    rw [← Q.dev_apply, hg, hg, P.dev_apply]
    simp [conjugateDevelopingPair]
  · refine eq_of_forall_apply_dev_eq hloc P.exists_mem_atlas P.dev_eventuallyEq fun p => ?_
    rw [← hg, hk]
    rfl

/-- Property. The new developing pair is complete exactly when the old one is. -/
theorem isComplete_conjugateDevelopingPair_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (P : DevelopingPair e) : (conjugateDevelopingPair g P).IsComplete ↔ P.IsComplete := by
  have h (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : DevelopingPair e) (hP : P.IsComplete) :
      (conjugateDevelopingPair g P).IsComplete :=
    hP.homeomorph_comp g.toHomeomorph
  refine ⟨fun hP => ?_, h g P⟩
  have := h g⁻¹ _ hP
  rwa [← conjugateDevelopingPair_mul, inv_mul_cancel, conjugateDevelopingPair_one] at this

/-- Example. For a complete hyperbolic manifold `H³/Γ` with the identity of `H³` as developing map,
the isometry `g` gives the developing map `g` and the holonomy `γ ↦ g * γ * g⁻¹`. -/
theorem conjugateDevelopingPair_developingPair (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (S : CompleteStructure X) :
    (conjugateDevelopingPair g S.developingPair).dev = g ∧
      ∀ γ : S.Γ, (conjugateDevelopingPair g S.developingPair).hol γ =
        g * (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * g⁻¹ :=
  ⟨rfl, fun _ => rfl⟩

/-- Property. A Möbius transformation conjugates the holonomy within `PSL(2, ℂ)`. -/
theorem isHolonomyConj_conjugateDevelopingPair {S : CompleteStructure X}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (P : DevelopingPair S.homeomorph) :
    IsHolonomyConj P.hol (conjugateDevelopingPair (moebius A) P).hol :=
  ⟨A, fun _ => rfl⟩

/-- Value. The developing map of the congruence manifold of level `2 + i` of the Picard group,
followed by the translation by `1`, sends the point `(0, 1)` to `(1, 1)`. -/
theorem conjugateDevelopingPair_picardModel :
    (conjugateDevelopingPair (translation 1) picardModel.developingPair).dev
      (UpperHalfSpace.mk 0 1 one_pos) = UpperHalfSpace.mk 1 1 one_pos := by
  rw [(conjugateDevelopingPair_developingPair _ _).1]
  exact UpperHalfSpace.ext (by simp) (by simp)

/-- Non-example. The new developing pair is another one, although the hyperbolic structure is the
same. -/
theorem conjugateDevelopingPair_picardModel_ne :
    conjugateDevelopingPair (translation 1) picardModel.developingPair ≠
      picardModel.developingPair := by
  intro h
  have h1 := conjugateDevelopingPair_picardModel
  rw [h] at h1
  exact zero_ne_one (congrArg UpperHalfSpace.z h1)

/-- The change by an isometry is the transport of the developing pair along the identity, followed by
the isometry. -/
theorem conjugateDevelopingPair_eq (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P : DevelopingPair e) :
    conjugateDevelopingPair g P = Published2.DevelopingTransport.transport P e (.refl E) (.refl Γ)
      (fun _ _ => rfl) (fun _ => rfl) g :=
  conjugateDevelopingPair_eq_transport g P

end Published3.ConjugateDevelopingPairSanity
