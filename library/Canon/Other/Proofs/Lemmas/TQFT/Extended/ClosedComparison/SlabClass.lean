import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Slab
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceMap
import Canon.Other.Proofs.TQFT.BordismCategory
import Canon.Other.Proofs.TQFT.UnorientedBordismCategory

/-!
# The bordism class of a 2-cell between closed Moore bordisms

Signed maps between 2-bordisms which translate near the ends of straight intervals make
the slabs equivalent. So the class of a straight slab does not depend on the interval, nor on the
2-bordism within its 2-cell.

## Main definitions

* `MooreBordism.toObj M`: the curve as an object of the bordism category.
* `TwoCell.toBord`: the morphism of the bordism category of an oriented 2-cell;
* `TwoCell.toUnorientedBord`: that of unoriented bordisms, for any signs.
-/

open Set Filter Topology Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε]

/-- The curve of a closed oriented Moore bordism as an object of the bordism category. -/
abbrev MooreBordism.toObj
    (M : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty) : Bord 1 :=
  ⟨M.closedManifold⟩

/-- The curve of a closed Moore bordism as an object of unoriented bordisms. -/
abbrev MooreBordism.toUnorientedObj
    (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty) : UnorientedBord 1 :=
  ⟨M.curve⟩

namespace TwoBordism

section

variable {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
  {S S' : TwoBordism M N} {a b A B : ℝ}

/-- Mutually inverse signed maps give a diffeomorphism of surfaces. -/
theorem exists_diffeomorph_surface {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : IsSignedMap g S'.toSubmanifold S.toSubmanifold)
    (hgf : LeftInvOn g f S.toSubmanifold.carrier) (hfg : LeftInvOn f g S'.toSubmanifold.carrier) :
    ∃ G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface,
      ∀ z, S'.surfaceVal (G z) = f (S.surfaceVal z) := by
  set P := S.toSubmanifold
  set P' := S'.toSubmanifold
  let e : P.Space ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P'.Space :=
    { toFun := fun p ↦ P'.point _ (hf.1 (P.incl_mem p))
      invFun := fun p ↦ P.point _ (hg.1 (P'.incl_mem p))
      left_inv := fun p ↦ P.incl_injective (hgf (P.incl_mem p))
      right_inv := fun p ↦ P'.incl_injective (hfg (P'.incl_mem p))
      contMDiff_toFun := P'.contMDiff_of_incl (P.contMDiff_comp_incl hf.2.1)
      contMDiff_invFun := P.contMDiff_of_incl (P'.contMDiff_comp_incl hg.2.1) }
  exact ⟨(S.surfaceEquiv.symm.trans e).trans S'.surfaceEquiv,
    fun _ ↦ S'.surfaceVal_surfaceEquiv _⟩

/-- A diffeomorphism of surfaces given by a map which translates near the ends of straight slabs
matches their carriers and collars. -/
theorem IsStraight.slab_conditions (h : S.IsStraight a b) (h' : S'.IsStraight A B)
    {f : SurfaceAmbient → SurfaceAmbient}
    (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface)
    (hval : ∀ z, S'.surfaceVal (G z) = f (S.surfaceVal z))
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, f q ∈ heightSlab A B ↔ q ∈ heightSlab a b)
    (hlow : ∀ q ∈ S.toSubmanifold.carrier, q.1 ≤ a + 1 / 4 → f q = (q.1 + (A - a), q.2))
    (hhigh : ∀ q ∈ S.toSubmanifold.carrier, b - 1 / 4 ≤ q.1 → f q = (q.1 + (B - b), q.2)) :
    (∀ z, G z ∈ h'.slabPiece.carrier ↔ z ∈ h.slabPiece.carrier) ∧
      (∀ x, G ∘ h.slabPiece.inMap =ᶠ[𝓝 (x, 0)] h'.slabPiece.inMap) ∧
      ∀ y, G ∘ h.slabPiece.outMap =ᶠ[𝓝 (y, 0)] h'.slabPiece.outMap := by
  refine ⟨fun z ↦ ?_, fun x ↦ .of_forall fun p ↦ S'.isEmbedding_surfaceVal.injective ?_,
    fun y ↦ .of_forall fun p ↦ S'.isEmbedding_surfaceVal.injective ?_⟩
  · show (S'.surfaceVal (G z)).1 ∈ Icc A B ↔ (S.surfaceVal z).1 ∈ Icc a b
    rw [hval]
    exact hmem _ (S.range_surfaceVal ▸ mem_range_self z)
  · show S'.surfaceVal (G (endCollar _ _ _ p)) = S'.surfaceVal (endCollar _ _ _ p)
    rw [hval, hlow _ (S.range_surfaceVal ▸ mem_range_self _) (by
      rw [surfaceVal_climb h]
      exact (climb_mem a p.2).2.le), surfaceVal_climb h, surfaceVal_climb h']
    exact Prod.ext (by simp only [climb]; ring) rfl
  · show S'.surfaceVal (G (endCollar _ _ _ p)) = S'.surfaceVal (endCollar _ _ _ p)
    rw [hval, hhigh _ (S.range_surfaceVal ▸ mem_range_self _) (by
      rw [surfaceVal_descend h]
      exact (descend_mem b p.2).1.le), surfaceVal_descend h, surfaceVal_descend h']
    exact Prod.ext (by simp only [descend]; ring) rfl

/-- Slabs are equivalent as bordisms without orientation when signed maps carry one onto the other
and translate near the two ends. -/
theorem IsStraight.isEquivalent_slabPiece (h : S.IsStraight a b) (h' : S'.IsStraight A B)
    {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : IsSignedMap g S'.toSubmanifold S.toSubmanifold)
    (hgf : LeftInvOn g f S.toSubmanifold.carrier) (hfg : LeftInvOn f g S'.toSubmanifold.carrier)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, f q ∈ heightSlab A B ↔ q ∈ heightSlab a b)
    (hlow : ∀ q ∈ S.toSubmanifold.carrier, q.1 ≤ a + 1 / 4 → f q = (q.1 + (A - a), q.2))
    (hhigh : ∀ q ∈ S.toSubmanifold.carrier, b - 1 / 4 ≤ q.1 → f q = (q.1 + (B - b), q.2)) :
    UnorientedBordism.IsEquivalent (h.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve))
      (h'.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve)) :=
  let ⟨G, hval⟩ := exists_diffeomorph_surface hf hg hgf hfg
  let ⟨hc, hin, hout⟩ := h.slab_conditions h' G hval hmem hlow hhigh
  SmoothPiece.isEquivalent_of_diffeomorph _ _ G hc hin hout

/-- A function of straight slabs which takes equal values on slabs matched by signed maps, which
translate near the two ends, takes equal values on equivalent 2-bordisms. -/
theorem IsStraight.eq_of_invariant {α : Type*}
    (F : ∀ (T : TwoBordism M N) (s t : ℝ), T.IsStraight s t → α)
    (hF : ∀ {T T' : TwoBordism M N} {s t s' t' : ℝ} (hT : T.IsStraight s t)
      (hT' : T'.IsStraight s' t') {f g : SurfaceAmbient → SurfaceAmbient},
      IsSignedMap f T.toSubmanifold T'.toSubmanifold →
      IsSignedMap g T'.toSubmanifold T.toSubmanifold →
      LeftInvOn g f T.toSubmanifold.carrier → LeftInvOn f g T'.toSubmanifold.carrier →
      (∀ q ∈ T.toSubmanifold.carrier, f q ∈ heightSlab s' t' ↔ q ∈ heightSlab s t) →
      (∀ q ∈ T.toSubmanifold.carrier, q.1 ≤ s + 1 / 4 → f q = (q.1 + (s' - s), q.2)) →
      (∀ q ∈ T.toSubmanifold.carrier, t - 1 / 4 ≤ q.1 → f q = (q.1 + (t' - t), q.2)) →
      F T s t hT = F T' s' t' hT')
    (h : S.IsStraight a b) (h' : S'.IsStraight A B) (he : S.IsEquivalent S') :
    F S a b h = F S' A B h' := by
  have hmono : ∀ {T : TwoBordism M N} {s t s' t' : ℝ} (hT : T.IsStraight s t) (hs : s' ≤ s)
      (ht : t ≤ t'), F T s t hT = F T s' t' (hT.mono hs ht) := fun {T s t s' t'} hT hs ht ↦ by
    obtain ⟨f, g, hf, hg, hgf, hfg, hmf, hmg, hlow, hhigh⟩ := hT.exists_stretch hs ht
    refine hF hT _ hf hg (fun q _ ↦ hgf q) (fun q _ ↦ hfg q)
      (fun q _ ↦ ⟨fun hq ↦ ?_, fun hq ↦ hmf hq⟩) (fun q _ ↦ hlow q) fun q _ ↦ hhigh q
    rw [← hgf q]
    exact hmg hq
  obtain ⟨R, f, g, hf, hg, hgf, hfg, hfR, hgR⟩ := he
  set a₀ := min (min a A) (-(|R| + 1))
  set b₀ := max (max b B) (|R| + 1)
  have ha : a₀ ≤ a ∧ a₀ ≤ A ∧ a₀ ≤ -(|R| + 1) :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hb : b ≤ b₀ ∧ B ≤ b₀ ∧ |R| + 1 ≤ b₀ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hout : ∀ q : SurfaceAmbient, (q.1 < -|R| ∨ |R| < q.1) → q ∈ exterior R := fun q hq ↦
    .inl (lt_abs.2 (hq.symm.imp (fun h ↦ by linarith [le_abs_self R])
      fun h ↦ by linarith [le_abs_self R]))
  refine (hmono h ha.1 hb.1).trans ((?_ : _ = F S' a₀ b₀ (h'.mono ha.2.1 hb.2.1)).trans
    (hmono h' ha.2.1 hb.2.1).symm)
  refine hF _ _ hf hg hgf hfg (fun q hq ↦ ⟨fun hf' ↦ ?_,
    fun hq' ↦ ?_⟩) (fun q hq hq' ↦ ?_) fun q hq hq' ↦ ?_
  · by_contra hc
    refine hc ?_
    rw [← show f q = q from hfR ⟨hq, hout q (by
      rcases not_and_or.1 hc with h1 | h1
      · exact .inl (by linarith [not_le.1 h1, ha.2.2])
      · exact .inr (by linarith [not_le.1 h1, hb.2.2]))⟩]
    exact hf'
  · by_contra hc
    have hfix : g (f q) = f q := hgR ⟨hf.1 hq, hout _ (by
      rcases not_and_or.1 hc with h1 | h1
      · exact .inl (by linarith [not_le.1 h1, ha.2.2])
      · exact .inr (by linarith [not_le.1 h1, hb.2.2]))⟩
    rw [hgf hq] at hfix
    exact hc (hfix ▸ hq')
  · rw [show f q = q from hfR ⟨hq, hout q (.inl (by linarith [ha.2.2]))⟩]
    simp
  · rw [show f q = q from hfR ⟨hq, hout q (.inr (by linarith [hb.2.2]))⟩]
    simp

/-- The morphism of unoriented bordisms of a straight slab. -/
def unorientedSlabHom (h : S.IsStraight a b) : M.toUnorientedObj ⟶ N.toUnorientedObj :=
  UnorientedBord.homMk (h.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve))

theorem unorientedSlabHom_eq (h : S.IsStraight a b) (h' : S'.IsStraight A B)
    (he : S.IsEquivalent S') : unorientedSlabHom h = unorientedSlabHom h' :=
  IsStraight.eq_of_invariant (fun _ _ _ hT ↦ unorientedSlabHom hT)
    (fun hT hT' _ _ hf hg hgf hfg hmem hlow hhigh ↦ UnorientedBord.homMk_sound
      (hT.isEquivalent_slabPiece hT' hf hg hgf hfg hmem hlow hhigh)) h h' he

/-- The morphism of unoriented bordisms of a 2-bordism. -/
def toUnorientedBord (S : TwoBordism M N) : M.toUnorientedObj ⟶ N.toUnorientedObj :=
  unorientedSlabHom (S.exists_isStraight 0).choose_spec.choose_spec.2.2

theorem toUnorientedBord_eq (h : S.IsStraight a b) : S.toUnorientedBord = unorientedSlabHom h :=
  unorientedSlabHom_eq _ h (isEquivalent_equivalence.refl S)

end

variable {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
  {S S' : TwoBordism M N} {a b A B : ℝ}

/-- A diffeomorphism of surfaces given by a signed map preserves orientation. -/
theorem isOrientationPreserving_of_surfaceVal {f : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface)
    (hval : ∀ z, S'.surfaceVal (G z) = f (S.surfaceVal z)) :
    IsOrientationPreserving S.surfaceOrientation S'.surfaceOrientation G := by
  let e := (S.surfaceEquiv.trans G).trans S'.surfaceEquiv.symm
  have he : IsOrientationPreserving (-S.toSubmanifold.orientation) (-S'.toSubmanifold.orientation)
      e := isOrientationPreserving_neg_neg_iff.2 <| hf.isOrientationPreserving fun p ↦ by
    rw [← S.surfaceVal_surfaceEquiv p, ← hval]
    rfl
  have hG : ⇑G = ⇑((S.surfaceEquiv.symm.trans e).trans S'.surfaceEquiv) :=
    funext fun z ↦ by simp [e]
  rw [hG]
  exact S'.isOrientationPreserving_surfaceEquiv.comp
    (he.comp S.isOrientationPreserving_surfaceEquiv.symm_diffeomorph
      (e.mdifferentiable (by simp)) (S.surfaceEquiv.symm.mdifferentiable (by simp)))
    (S'.surfaceEquiv.mdifferentiable (by simp))
    ((e.mdifferentiable (by simp)).comp (S.surfaceEquiv.symm.mdifferentiable (by simp)))

/-- Mutually inverse signed maps give an orientation-preserving diffeomorphism of surfaces. -/
theorem exists_surfaceDiffeomorph {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : IsSignedMap g S'.toSubmanifold S.toSubmanifold)
    (hgf : LeftInvOn g f S.toSubmanifold.carrier) (hfg : LeftInvOn f g S'.toSubmanifold.carrier) :
    ∃ G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface,
      IsOrientationPreserving S.surfaceOrientation S'.surfaceOrientation G ∧
      ∀ z, S'.surfaceVal (G z) = f (S.surfaceVal z) :=
  let ⟨G, hval⟩ := exists_diffeomorph_surface hf hg hgf hfg
  ⟨G, isOrientationPreserving_of_surfaceVal hf G hval, hval⟩

/-- Straight slabs are equivalent when signed maps carry one onto the other and translate near
the two ends. -/
theorem IsStraight.isEquivalent_of_signedMap (h : S.IsStraight a b) (h' : S'.IsStraight A B)
    {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : IsSignedMap g S'.toSubmanifold S.toSubmanifold)
    (hgf : LeftInvOn g f S.toSubmanifold.carrier) (hfg : LeftInvOn f g S'.toSubmanifold.carrier)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, f q ∈ heightSlab A B ↔ q ∈ heightSlab a b)
    (hlow : ∀ q ∈ S.toSubmanifold.carrier, q.1 ≤ a + 1 / 4 → f q = (q.1 + (A - a), q.2))
    (hhigh : ∀ q ∈ S.toSubmanifold.carrier, b - 1 / 4 ≤ q.1 → f q = (q.1 + (B - b), q.2)) :
    Bordism.IsEquivalent h.slab.toBordism h'.slab.toBordism := by
  obtain ⟨G, hG, hval⟩ := exists_surfaceDiffeomorph hf hg hgf hfg
  obtain ⟨hc, hin, hout⟩ := h.slab_conditions h' G hval hmem hlow hhigh
  exact CollaredPiece.isEquivalent_of_diffeomorph h.slab h'.slab G hG hc hin hout

/-- The morphism of the bordism category of a straight slab. -/
def slabHom (h : S.IsStraight a b) : M.toObj ⟶ N.toObj := Bord.homMk h.slab.toBordism

theorem slabHom_eq (h : S.IsStraight a b) (h' : S'.IsStraight A B) (he : S.IsEquivalent S') :
    slabHom h = slabHom h' :=
  IsStraight.eq_of_invariant (fun _ _ _ hT ↦ slabHom hT)
    (fun hT hT' _ _ hf hg hgf hfg hmem hlow hhigh ↦ Bord.homMk_sound
      (hT.isEquivalent_of_signedMap hT' hf hg hgf hfg hmem hlow hhigh)) h h' he

/-- The morphism of the bordism category of a 2-bordism. -/
def toBord (S : TwoBordism M N) : M.toObj ⟶ N.toObj :=
  slabHom (S.exists_isStraight 0).choose_spec.choose_spec.2.2

theorem toBord_eq (h : S.IsStraight a b) : S.toBord = slabHom h :=
  slabHom_eq _ h (isEquivalent_equivalence.refl S)

end TwoBordism

variable {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}

/-- The morphism of the bordism category of a 2-cell between closed Moore bordisms: the class of
a straight slab. -/
def TwoCell.toBord : TwoCell M N → (M.toObj ⟶ N.toObj) :=
  Quotient.lift (s := TwoBordism.setoid M N) TwoBordism.toBord fun S S' he ↦
    (TwoBordism.slabHom_eq _ _ he : S.toBord = S'.toBord)

theorem TwoCell.toBord_mk {S : TwoBordism M N} {a b : ℝ} (h : S.IsStraight a b) :
    TwoCell.toBord (TwoCell.mk S) = TwoBordism.slabHom h :=
  TwoBordism.toBord_eq h

/-- The morphism of unoriented bordisms of a 2-cell between closed Moore bordisms: the class of a
straight slab. -/
def TwoCell.toUnorientedBord
    {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} :
    TwoCell M N → (M.toUnorientedObj ⟶ N.toUnorientedObj) :=
  Quotient.lift (s := TwoBordism.setoid M N) TwoBordism.toUnorientedBord fun S S' he ↦
    (TwoBordism.unorientedSlabHom_eq _ _ he : S.toUnorientedBord = S'.toUnorientedBord)

theorem TwoCell.toUnorientedBord_mk
    {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
    {S : TwoBordism M N} {a b : ℝ} (h : S.IsStraight a b) :
    TwoCell.toUnorientedBord (TwoCell.mk S) = TwoBordism.unorientedSlabHom h :=
  TwoBordism.toUnorientedBord_eq h

end Canon
