import Canon.Other.Proofs.Lemmas.TQFT.Extended.ArcIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.Extended.DiffeoIso
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.TailSlide
import Canon.Other.Proofs.TQFT.Extended.GraphCell

/-!
# Sweeps

A sweep is the 2-morphism of a diffeomorphism which is the identity far out. Sweeps are closed
under composition, inverses and disjoint union and contain the graph cells; two sweeps onto a
bordism of arcs are equal. A diffeomorphism between two 2-bordisms along diffeomorphisms of their
ends exchanges them past the sweeps of these.

## Main definitions

* `TwoCell.IsSweep η`: sweeps.

## Main results

* `TwoCell.eq_of_isSweep`: sweeps onto arcs are unique.
* `TwoCell.exists_sweep_exchange`: 2-bordisms diffeomorphic along their ends differ by sweeps.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace TwoCell

/-- A sweep: a 2-morphism to which the cylinder on its source is diffeomorphic along the identity
and a diffeomorphism that is the identity far out. -/
class IsSweep {K K' : X ⟶ Y} (η : K ⟶ K') : Prop where
  exists_along : ∃ (φ : MooreBordism.Diffeo K K') (S : TwoBordism K K'),
    (∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → φ.toFun p = p) ∧
      TwoCell.mk S = η ∧
      TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl K) φ (TwoBordism.id K) S

variable {K K' K'' : X ⟶ Y}

/-- The 2-morphism to which a cylinder is diffeomorphic along a diffeomorphism keeping positions far
out is a sweep. -/
theorem isSweep_of_along {φ : MooreBordism.Diffeo K K'}
    (hfix : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    {S : TwoBordism K K'}
    (hS : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl K) φ (TwoBordism.id K) S) :
    IsSweep (K := K) (K' := K') (TwoCell.mk S) :=
  let ⟨φ', h', hS'⟩ := exists_exact_diffeo φ hfix hS
  ⟨φ', S, h', rfl, hS'⟩

/-- The 2-morphism of a diffeomorphism is a sweep. -/
theorem isSweep_ofDiffeo (φ : MooreBordism.Diffeo K K')
    (h : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    IsSweep (K := K) (K' := K') (ofDiffeo φ h) := by
  obtain ⟨S, hS, hA⟩ := exists_rep_ofDiffeo φ h
  exact hS ▸ isSweep_of_along h hA

/-- Sweeps onto a bordism of arcs are equal. -/
theorem eq_of_isSweep (hK : MooreBordism.IsArcs K') (η θ : K ⟶ K') [h : IsSweep η]
    [h' : IsSweep θ] : η = θ := by
  obtain ⟨φ, S, ⟨R, hR⟩, rfl, hS⟩ := h.exists_along
  obtain ⟨φ', S', ⟨R', hR'⟩, rfl, hS'⟩ := h'.exists_along
  exact mk_eq_mk_of_isArcs hK ⟨R, fun p hp hp' ↦ by rw [hR p hp hp']⟩
    ⟨R', fun p hp hp' ↦ by rw [hR' p hp hp']⟩ hS hS'

/-- A cylinder between bordisms with one curve is a sweep. -/
instance isSweep_ofShapeEq
    (h : MooreBordism.toSubmanifold K = MooreBordism.toSubmanifold K') :
    IsSweep (K := K) (K' := K') (ofShapeEq h) :=
  ⟨.ofEq h, _, ⟨0, fun _ _ _ ↦ rfl⟩, rfl, _root_.id, _root_.id,
    SignedSubmanifold.isSignedMap_id _, SignedSubmanifold.isSignedMap_id _, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, TwoBordism.hasBoundary_id _, TwoBordism.hasBoundary_id _⟩

/-- The identity is a sweep. -/
instance isSweep_id (K : X ⟶ Y) : IsSweep (𝟙 K) :=
  ⟨.refl K, TwoBordism.id K, ⟨0, fun _ _ _ ↦ rfl⟩, rfl,
    TwoBordism.isDiffeomorphicAlong_id (MooreBordism.Diffeo.refl K)⟩

/-- An identification is a sweep. -/
instance isSweep_eqToHom (h : K = K') : IsSweep (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  infer_instance

/-- A composite of sweeps is a sweep. -/
instance isSweep_comp (η : K ⟶ K') (θ : K' ⟶ K'') [h : IsSweep η] [h' : IsSweep θ] :
    IsSweep (η ≫ θ) := by
  obtain ⟨φ, S, ⟨R, hR⟩, rfl, hS⟩ := h.exists_along
  obtain ⟨ψ, T, ⟨R', hR'⟩, rfl, hT⟩ := h'.exists_along
  have h₂ := ((TwoBordism.isDiffeomorphicAlong_id φ).trans hT).congr (φ₁ := φ)
    (ψ₁ := φ.trans ψ) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨V, hV⟩ := TwoBordism.exists_isVertComp S T
  refine ⟨φ.trans ψ, V, ⟨max R R', fun p hp hp' ↦ ?_⟩, (TwoCell.vcomp_mk hV).symm,
    hS.vcomp h₂ (TwoBordism.isVertComp_id_right _) hV⟩
  show ψ.toFun (φ.toFun p) = p
  rw [hR p hp ((le_max_left _ _).trans_lt hp'), hR' p ?_ ((le_max_right _ _).trans_lt hp')]
  have hm := φ.isSignedMap_toFun.1 hp
  rwa [hR p hp ((le_max_left _ _).trans_lt hp')] at hm

/-- The inverse of an invertible sweep is a sweep. -/
instance isSweep_inv (e : K ≅ K') [h : IsSweep e.hom] : IsSweep e.inv := by
  obtain ⟨φ, S, ⟨R, hR⟩, hSe, hS⟩ := h.exists_along
  have hfix : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2 :=
    ⟨R, fun p hp hp' ↦ by rw [hR p hp hp']⟩
  obtain ⟨S', hS'⟩ :=
    TwoBordism.exists_isDiffeomorphicAlong φ.symm (φ.exists_invFun_position hfix)
  have he : e.inv = TwoCell.mk S' := by
    rw [← cancel_epi e.hom, e.hom_inv_id, ← hSe]
    exact (comp_eq_id_of_isDiffeomorphicAlong hS hS').symm
  rw [he]
  exact isSweep_of_along (φ.exists_invFun_position hfix) hS'

/-- A sweep is invertible. -/
theorem exists_inv_of_isSweep (η : K ⟶ K') [h : IsSweep η] :
    ∃ (e : K ≅ K'), e.hom = η ∧ IsSweep e.inv := by
  obtain ⟨φ, S, ⟨R, hR⟩, hSe, hS⟩ := h.exists_along
  have hfix : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2 :=
    ⟨R, fun p hp hp' ↦ by rw [hR p hp hp']⟩
  obtain ⟨S', hS'⟩ :=
    TwoBordism.exists_isDiffeomorphicAlong φ.symm (φ.exists_invFun_position hfix)
  refine ⟨⟨η, TwoCell.mk S', ?_, ?_⟩, rfl, isSweep_of_along (φ.exists_invFun_position hfix) hS'⟩
  · rw [← hSe]
    exact comp_eq_id_of_isDiffeomorphicAlong hS hS'
  · rw [← hSe]
    exact comp_eq_id_of_isDiffeomorphicAlong (φ := φ.symm) hS' hS

/-- A graph cell is a sweep. -/
instance (priority := low) isSweep_of_isGraphCell (η : K ⟶ K') [h : IsGraphCell η] :
    IsSweep η := by
  obtain ⟨μ, μ', he, -⟩ := h.exists_corresponds
  let := μ
  let := μ'
  rw [eq_of_isGraphCell η (graphIso he).hom]
  have : ∀ {A B : X ⟶ Y} (φ : MooreBordism.Relabelling A B) hs ht,
      IsSweep (K := A) (K' := B) (TwoCell.ofRelabelling φ hs ht).hom :=
    fun φ hs ht ↦ isSweep_ofDiffeo φ.toDiffeo (exists_fix φ hs ht)
  simp only [graphIso, Iso.trans_hom]
  exact @isSweep_comp _ _ _ _ _ _ _ _ _ (isSweep_ofShapeEq _)
    (@isSweep_comp _ _ _ _ _ _ _ _ _ (this _ _ _) (isSweep_ofShapeEq _))

/-- A disjoint union of sweeps is a sweep. -/
instance isSweep_sumHom₂ {L L' : X' ⟶ Y'} (η : K ⟶ K') (θ : L ⟶ L') [h : IsSweep η]
    [h' : IsSweep θ] : IsSweep (BordismPoints.sumHom₂ η θ) := by
  obtain ⟨φ, S, ⟨R, hR⟩, rfl, hS⟩ := h.exists_along
  obtain ⟨ψ, T, ⟨R', hR'⟩, rfl, hT⟩ := h'.exists_along
  refine ⟨φ.disjUnion ψ, S.disjUnion T, ⟨max R R', ?_⟩, (TwoCell.disjUnion_mk S T).symm, ?_⟩
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hq
    · show pointTags.prodId.unionMap φ.toFun ψ.toFun (pointTags.prodId.left.toFun x) = _
      rw [SignedSubmanifold.Tagging.unionMap_left, hR x hx ((le_max_left _ _).trans_lt hq)]
    · show pointTags.prodId.unionMap φ.toFun ψ.toFun (pointTags.prodId.right.toFun x) = _
      rw [SignedSubmanifold.Tagging.unionMap_right, hR' x hx ((le_max_right _ _).trans_lt hq)]
  · rw [← TwoBordism.id_disjUnion_id]
    exact (hS.disjUnion hT).congr (fun q hq ↦ by
      rcases hq with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
      · exact SignedSubmanifold.Tagging.unionMap_left _ _ _ _
      · exact SignedSubmanifold.Tagging.unionMap_right _ _ _ _) fun _ _ ↦ rfl

/-- Two 2-bordisms diffeomorphic along diffeomorphisms of their ends which are the identity far out
are exchanged past the sweeps of these. -/
theorem exists_sweep_exchange {L L' : X ⟶ Y} {φ : MooreBordism.Diffeo K L}
    {ψ : MooreBordism.Diffeo K' L'} {S : TwoBordism K K'} {T : TwoBordism L L'}
    (hφ : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    (hψ : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K').carrier, R < |p.1| → (ψ.toFun p).2 = p.2)
    (h : TwoBordism.IsDiffeomorphicAlong φ ψ S T) :
    ∃ (σ : K ⟶ L) (τ : K' ⟶ L'), IsSweep σ ∧ IsSweep τ ∧
      (TwoCell.mk S : K ⟶ K') ≫ τ = σ ≫ (TwoCell.mk T : L ⟶ L') := by
  obtain ⟨P, hP⟩ := TwoBordism.exists_isDiffeomorphicAlong φ hφ
  obtain ⟨Q, hQ⟩ := TwoBordism.exists_isDiffeomorphicAlong ψ hψ
  obtain ⟨U, hU⟩ := TwoBordism.exists_isVertComp S Q
  obtain ⟨V, hV⟩ := TwoBordism.exists_isVertComp P T
  refine ⟨TwoCell.mk P, TwoCell.mk Q, isSweep_of_along hφ hP, isSweep_of_along hψ hQ, ?_⟩
  have h₁ := (TwoBordism.IsDiffeomorphicAlong.refl S).vcomp hQ
    (TwoBordism.isVertComp_id_right S) hU
  have h₂ := hP.vcomp h (TwoBordism.isVertComp_id_left S) hV
  have e := (h₁.symm.trans h₂).isEquivalent (fun _ _ ↦ rfl) fun q hq ↦ ψ.right_inv hq
  exact (TwoCell.vcomp_mk hU).trans
    ((TwoCell.mk_eq_mk_iff.2 e).trans (TwoCell.vcomp_mk hV).symm)

end TwoCell

end Canon
