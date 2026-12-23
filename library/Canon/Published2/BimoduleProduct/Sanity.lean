import Canon.Lemmas.BraidedDualizability.Associator
import Canon.Lemmas.BraidedDualizability.TwoCells.AssociatorNaturality
import Canon.Lemmas.BraidedDualizability.TwoCells.Pentagon
import Canon.Lemmas.BraidedDualizability.TwoCells.Triangle
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence
import Canon.PrTensor.InducedFunctor.Sanity
import Canon.Published2.BimoduleProduct

/-!
# Tests of the constraints of the composition of bimodule categories

* Associators and unitors exist, are equivalences, and are unique up to isomorphism.
* The left unitor takes `a ⊠ m` to the action of `a` on `m`; for the presentation of a bimodule
  category by its own action it is the identity.
* The pentagon and the triangle, for centered bimodule categories.
-/

namespace Published2.BimoduleProduct.Sanity

open CategoryTheory PrTensor MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Bimodule

variable {A B C D : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C} {K : BimodCatB C D} {P : BimodCatB A C}
  {Q : BimodCatB B D} {X Y : BimodCatB A D} (cP : BimodCatB.Composite M N P) (cX : BimodCatB.Composite P K X)
  (cQ : BimodCatB.Composite N K Q) (cY : BimodCatB.Composite M Q Y)

/-- Composition is associative: there is an associator, and it is an equivalence. -/
theorem exists_isAssociator :
    ∃ a : X ⟶ Y, IsAssociator cP cX cQ cY a ∧ a.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨a, ha, h, he⟩ := BraidedDualizability.Associator.exists_isAssociator_isEquivalence
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct cQ.isRelativeDeligneKellyProduct
    cY.isRelativeDeligneKellyProduct cP.bimoduleStructure.2 cX.bimoduleStructure.2 cQ.bimoduleStructure.2
    cY.bimoduleStructure.2 P.leftAction_bilinear.1 P.rightAction_bilinear.1 Q.leftAction_bilinear.1
    X.leftAction_bilinear.1 X.rightAction_bilinear.1 Y.leftAction_bilinear.1 Y.rightAction_bilinear.1
  exact ⟨⟨a, ha.2.2⟩, h, he⟩

/-- The associator is unique up to isomorphism. -/
theorem nonempty_iso_of_isAssociator {a a' : X ⟶ Y} (h : IsAssociator cP cX cQ cY a)
    (h' : IsAssociator cP cX cQ cY a') : Nonempty (a ≅ a') := by
  obtain ⟨-, hX, -, -, e, he⟩ := h
  obtain ⟨-, -, -, -, e', he'⟩ := h'
  have := Y.isLocallyPresentable
  have hc : ∀ b : X ⟶ Y, IsCocontinuousLinear k b.toBimoduleFunctor.toFunctor := fun b =>
    ⟨b.toBimoduleFunctor.isRightExactLinear.1, b.toBimoduleFunctor.isRightExactLinear.2.1, b.preservesColimits⟩
  obtain ⟨η⟩ := BraidedDualizability.TwoCells.nonempty_iso_of_isAssociatorIso cP.isRelativeDeligneKellyProduct
    cX.isRelativeDeligneKellyProduct hX P.leftAction_bilinear.1 P.rightAction_bilinear.1 X.leftAction_bilinear.1
    X.rightAction_bilinear.1 Y.leftAction_bilinear.1 Y.rightAction_bilinear.1 (hc a) (hc a') he he'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

variable {M' : BimodCatB A B}

/-- The tensor category acting on the left is a left unit: there is a left unitor, and it is an
equivalence. -/
theorem exists_isLeftUnitor (c : BimodCatB.Composite (BimodCatB.regular A) M M') :
    ∃ l : M' ⟶ M, IsLeftUnitor c l ∧ l.toBimoduleFunctor.toFunctor.IsEquivalence :=
  BimodCatB.Composite.exists_hom_isEquivalence c (BimodCatB.Composite.ofLeftAction M)

/-- The tensor category acting on the right is a right unit: there is a right unitor, and it is an
equivalence. -/
theorem exists_isRightUnitor (c : BimodCatB.Composite M (BimodCatB.regular B) M') :
    ∃ r : M' ⟶ M, IsRightUnitor c r ∧ r.toBimoduleFunctor.toFunctor.IsEquivalence :=
  BimodCatB.Composite.exists_hom_isEquivalence c (BimodCatB.Composite.ofRightAction M)

/-- The left unitor is unique up to isomorphism. -/
theorem isLeftUnitor_iff_nonempty_iso {c : BimodCatB.Composite (BimodCatB.regular A) M M'} {l : M' ⟶ M}
    (h : IsLeftUnitor c l) (l' : M' ⟶ M) : IsLeftUnitor c l' ↔ Nonempty (l' ≅ l) :=
  BimodCatB.IsInducedFunctor.iff_nonempty_iso h l'

/-- The right unitor is unique up to isomorphism. -/
theorem isRightUnitor_iff_nonempty_iso {c : BimodCatB.Composite M (BimodCatB.regular B) M'} {r : M' ⟶ M}
    (h : IsRightUnitor c r) (r' : M' ⟶ M) : IsRightUnitor c r' ↔ Nonempty (r' ≅ r) :=
  BimodCatB.IsInducedFunctor.iff_nonempty_iso h r'

/-- For the presentation of a bimodule category by its left action the left unitor is the
identity. -/
theorem isLeftUnitor_ofLeftAction_iff (l : M ⟶ M) :
    IsLeftUnitor (BimodCatB.Composite.ofLeftAction M) l ↔ Nonempty (l ≅ 𝟙 M) :=
  BimodCatB.isInducedFunctor_id_iff _ l

/-- For the presentation of a bimodule category by its right action the right unitor is the
identity. -/
theorem isRightUnitor_ofRightAction_iff (r : M ⟶ M) :
    IsRightUnitor (BimodCatB.Composite.ofRightAction M) r ↔ Nonempty (r ≅ 𝟙 M) :=
  BimodCatB.isInducedFunctor_id_iff _ r

/-- The left unitor takes `a ⊠ m` to the action of `a` on `m`. -/
theorem nonempty_iso_of_isLeftUnitor {c : BimodCatB.Composite (BimodCatB.regular A) M M'} {l : M' ⟶ M}
    (h : IsLeftUnitor c l) (a : A.carrier) (m : M.carrier) :
    Nonempty (l.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj a).obj m) ≅ a ⊙ₗ m) :=
  BimodCatB.IsInducedFunctor.nonempty_obj_iso h a m

/-- The right unitor takes `m ⊠ b` to the action of `b` on `m`. -/
theorem nonempty_iso_of_isRightUnitor {c : BimodCatB.Composite M (BimodCatB.regular B) M'} {r : M' ⟶ M}
    (h : IsRightUnitor c r) (m : M.carrier) (b : B.carrier) :
    Nonempty (r.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj b) ≅ m ⊙ᵣ b) :=
  BimodCatB.IsInducedFunctor.nonempty_obj_iso h m b

end Bimodule

section Centered

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M MR : CenteredBimod C D} {N RN : CenteredBimod D E}
  {X Y Z : CenteredBimod C E}

/-- The triangle: `(M ⊠ D) ⊠ N ⟶ M ⊠ (D ⊠ N) ⟶ M ⊠ N` is the right unitor of `M` on the first
factor. -/
theorem triangle (cP : CenteredBimod.Composite M (CenteredBimod.regular D) MR)
    (cX : CenteredBimod.Composite MR N X) (cQ : CenteredBimod.Composite (CenteredBimod.regular D) N RN)
    (cY : CenteredBimod.Composite M RN Y) (cZ : CenteredBimod.Composite M N Z) {a : X ⟶ Y}
    (ha : IsAssociator cP.toComposite cX.toComposite cQ.toComposite cY.toComposite a.toHom) {r : MR ⟶ M}
    {l : RN ⟶ N} (hr : IsRightUnitor cP.toComposite r.toHom) (hl : IsLeftUnitor cQ.toComposite l.toHom)
    {rN : X ⟶ Z} {Ml : Y ⟶ Z} (hrN : CenteredBimod.IsInducedFunctor cX cZ r (𝟙 N) rN)
    (hMl : CenteredBimod.IsInducedFunctor cY cZ (𝟙 M) l Ml) : Nonempty (a ≫ Ml ≅ rN) :=
  BraidedDualizability.TwoCells.nonempty_iso_associator_triangle cP cX cQ cY cZ ha
    (BraidedDualizability.isRightUnitBimodComposite_ofRightAction _)
    (BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction _) hr hl hrN hMl

/-- The pentagon: both ways from `((M ⊠ N) ⊠ K) ⊠ L` to `M ⊠ (N ⊠ (K ⊠ L))` are isomorphic. -/
theorem pentagon {F G : CentralAlg A B} {K : CenteredBimod E F} {L : CenteredBimod F G} {MN : CenteredBimod C E}
    {NK : CenteredBimod D F} {KL : CenteredBimod E G} {S S' : CenteredBimod C F} {T T' : CenteredBimod D G}
    {U V W U' V' : CenteredBimod C G}
    {cMN : CenteredBimod.Composite M N MN} {cNK : CenteredBimod.Composite N K NK}
    {cKL : CenteredBimod.Composite K L KL} {cS : CenteredBimod.Composite MN K S}
    {cS' : CenteredBimod.Composite M NK S'} {cT : CenteredBimod.Composite NK L T}
    {cT' : CenteredBimod.Composite N KL T'} {cU : CenteredBimod.Composite S L U}
    {cV : CenteredBimod.Composite MN KL V} {cW : CenteredBimod.Composite M T' W}
    {cU' : CenteredBimod.Composite S' L U'} {cV' : CenteredBimod.Composite M T V'}
    {a₁ : U ⟶ V} {a₂ : V ⟶ W} {a₃ : S ⟶ S'} {a₄ : T ⟶ T'} {b₁ : U ⟶ U'} {b₂ : U' ⟶ V'} {b₃ : V' ⟶ W}
    (h₁ : IsAssociator cS.toComposite cU.toComposite cKL.toComposite cV.toComposite a₁.toHom)
    (h₂ : IsAssociator cMN.toComposite cV.toComposite cT'.toComposite cW.toComposite a₂.toHom)
    (h₃ : IsAssociator cMN.toComposite cS.toComposite cNK.toComposite cS'.toComposite a₃.toHom)
    (h₄ : IsAssociator cNK.toComposite cT.toComposite cKL.toComposite cT'.toComposite a₄.toHom)
    (h₅ : IsAssociator cS'.toComposite cU'.toComposite cT.toComposite cV'.toComposite b₂.toHom)
    (hb₁ : CenteredBimod.IsInducedFunctor cU cU' a₃ (𝟙 L) b₁)
    (hb₃ : CenteredBimod.IsInducedFunctor cV' cW (𝟙 M) a₄ b₃) : Nonempty (a₁ ≫ a₂ ≅ b₁ ≫ b₂ ≫ b₃) :=
  BraidedDualizability.TwoCells.nonempty_iso_associator_pentagon cMN cS cU cNK cS' cU' cT cV' cKL cV cT' cW h₁ h₂ h₃
    hb₁ h₅ h₄ hb₃

end Centered

end Published2.BimoduleProduct.Sanity
