import Canon.AlgebraicGeometry.RanSpace.HorizontalSection
import Canon.AlgebraicGeometry.RanSpace.Nested
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

universe u v w

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- The `R`-points of `Ran⊆`: pairs `(x ⊆ x')` of points of `Ran`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
abbrev RanSubsetPoints (T : Type u) : Type u := {q : RanPoints T × RanPoints T // q.1.1 ⊆ q.2.1}

/-- The multidiscs with poles `D_{x'} − x`, `x ⊆ x'`, over a choice `D` of `D_x`, `D_x − x`.
`O(D_{x'} − x)` is universal among horizontal `O(D_{x'})`-algebras in which `I_x` becomes the
unit ideal. `D_x ↪ D_{x'}` is the map `O(D_{x'}) → O(D_x)` whose composite with every
`O(D_x) → (A ⊗ R) ⧸ I_x^n` factors through `(A ⊗ R) ⧸ I_{x'}^n`, as `I_{x'} ≤ I_x`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
structure RanDiskData.PoleData (D : RanDiskData c) where
  /-- `D_{x'} − x`. -/
  polesDisk (R : Type u) [CommRing R] [Algebra k R] : RanSubsetPoints (A →ₐ[k] R) → DAlgCat c
  /-- Restriction along `D_{x'} − x ↪ D_{x'}`. -/
  localize (R : Type u) [CommRing R] [Algebra k R] (q : RanSubsetPoints (A →ₐ[k] R)) :
    D.disk R q.1.2 ⟶ polesDisk R q
  map_localize (R : Type u) [CommRing R] [Algebra k R] (q : RanSubsetPoints (A →ₐ[k] R)) :
    Ideal.map (D.diskRestrict R q.1.2 ≫ localize R q).toRingHom (ranIdeal q.1.1) = ⊤
  polesDisk_universal (R : Type u) [CommRing R] [Algebra k R] (q : RanSubsetPoints (A →ₐ[k] R))
    (T : DAlgCat c) (f : D.disk R q.1.2 ⟶ T)
    (hf : Ideal.map (D.diskRestrict R q.1.2 ≫ f).toRingHom (ranIdeal q.1.1) = ⊤) :
    ∃! h : polesDisk R q ⟶ T, localize R q ≫ h = f
  /-- Restriction along `D_x ↪ D_{x'}`. -/
  diskShrink (R : Type u) [CommRing R] [Algebra k R] (q : RanSubsetPoints (A →ₐ[k] R)) :
    D.disk R q.1.2 ⟶ D.disk R q.1.1
  diskRestrict_diskShrink (R : Type u) [CommRing R] [Algebra k R]
    (q : RanSubsetPoints (A →ₐ[k] R)) :
    D.diskRestrict R q.1.2 ≫ diskShrink R q = D.diskRestrict R q.1.1
  diskShrink_evalₐ (R : Type u) [CommRing R] [Algebra k R] (q : RanSubsetPoints (A →ₐ[k] R))
    (n : ℕ) : (AdicCompletion.evalₐ (ranIdeal q.1.1) n).toRingHom.comp
      ((D.diskEquiv R q.1.1).toRingHom.comp (diskShrink R q).toRingHom) =
    (Ideal.Quotient.factor (Ideal.pow_right_mono (show ranIdeal q.1.2 ≤ ranIdeal q.1.1 by
      classical
      unfold ranIdeal
      rw [← Finset.prod_sdiff (Set.Finite.toFinset_subset_toFinset.2 q.2)]
      exact Ideal.mul_le_right) n)).comp
      ((AdicCompletion.evalₐ (ranIdeal q.1.2) n).toRingHom.comp (D.diskEquiv R q.1.2).toRingHom)

namespace RanDiskData.PoleData

variable {D : RanDiskData c} (P : D.PoleData) (Z : DAlgCat c) (R : Type u) [CommRing R]
  [Algebra k R]

/-- Restriction along `D_x − x ↪ D_{x'} − x`, induced by `D_x ↪ D_{x'}`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
def restrictSmall (q : RanSubsetPoints (A →ₐ[k] R)) : P.polesDisk R q ⟶ D.puncturedDisk R q.1.1 :=
  (P.polesDisk_universal R q _ (P.diskShrink R q ≫ D.puncture R q.1.1) (by
    rw [← Category.assoc, P.diskRestrict_diskShrink]; exact D.map_puncture R q.1.1)).choose

/-- Restriction along `D_{x'} − x' ↪ D_{x'} − x` (as `I_{x'} ≤ I_x`).
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
def restrictBig (q : RanSubsetPoints (A →ₐ[k] R)) : P.polesDisk R q ⟶ D.puncturedDisk R q.1.2 :=
  (P.polesDisk_universal R q _ (D.puncture R q.1.2) (eq_top_iff.2 <|
    (D.map_puncture R q.1.2).symm.le.trans <| Ideal.map_mono <| by
      classical
      unfold ranIdeal
      rw [← Finset.prod_sdiff (Set.Finite.toFinset_subset_toFinset.2 q.2)]
      exact Ideal.mul_le_right)).choose

/-- `L^{mer,reg}_∇(Z)_{Ran⊆} → Ran⊆`: pairs `((x ⊆ x'), σ)`, `σ` a horizontal section of `Z` over
`D_{x'} − x`, i.e. over `D_{x'}` with poles allowed along `x`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
def polesSections : Type u := Σ q : RanSubsetPoints (A →ₐ[k] R), Z.sections (P.polesDisk R q)

/-- `pr^Z_small : L^{mer,reg}_∇(Z)_{Ran⊆} → L_∇(Z)`, `((x ⊆ x'), σ) ↦ (x, σ|_{D_x − x})`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
def prSmall : P.polesSections Z R → D.horizontalLoops Z R := fun p =>
  ⟨p.1.1.1, (P.restrictSmall R p.1).mapSections Z p.2⟩

/-- `pr^Z_big : L^{mer,reg}_∇(Z)_{Ran⊆} → L_∇(Z)`, `((x ⊆ x'), σ) ↦ (x', σ|_{D_{x'} − x'})`.
See more: GLC II (Kac–Moody localization and the FLE), §F.3.1, unnumbered, eq. (F.15).
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
def prBig : P.polesSections Z R → D.horizontalLoops Z R := fun p =>
  ⟨p.1.1.2, (P.restrictBig R p.1).mapSections Z p.2⟩

end RanDiskData.PoleData

namespace AffineScheme

variable {OpP LSmerP LSregP LSmerM LSregM : AffineScheme.{u}ᵒᵖ ⥤ Type u} (r : OpP ⟶ LSmerP)
  (jP : LSregP ⟶ LSmerP) (resM : LSmerP ⟶ LSmerM) (jM : LSregM ⟶ LSmerM)
  (resMreg : LSregP ⟶ LSregM) (h : jP ≫ resM = resMreg ≫ jM)

/-- The map `ι : Op^{mon-free P̌^-}_{Ǧ,P̌^-} → Op^{mon-free M̌}_{Ǧ,P̌^-}` of (4.6), from
`Op^mer_{Ǧ,P̌^-} ×_{LS^mer_{P̌^-}} LS^reg_{P̌^-}` to `Op^mer_{Ǧ,P̌^-} ×_{LS^mer_M̌} LS^reg_M̌`
(`r : Op^mer_{Ǧ,P̌^-} → LS^mer_{P̌^-}`, `resM : LS^mer_{P̌^-} → LS^mer_M̌`): the identity on
opers, `LS^reg_{P̌^-} → LS^reg_M̌` on regular local systems.
See more: GLC III: Compatibility with parabolic induction, §4.3.2, eq. (4.6).
Catalogue: rt-def-formal-completion-mon-free. -/
def monodromyFreeLeviMap : pullback r jP ⟶ pullback (r ≫ resM) jM :=
  pullback.map r jP (r ≫ resM) jM (𝟙 _) resMreg resM (Category.id_comp _).symm h

/-- The formal completion of `Op^{mon-free M̌}_{Ǧ,P̌^-}` along `ι` (4.6), as a sub-prestack of
`Op^{mon-free M̌}_{Ǧ,P̌^-}`.
See more: GLC III: Compatibility with parabolic induction, §4.4, introductory paragraph.
Catalogue: rt-def-formal-completion-mon-free. -/
def monodromyFreeCompletion : Subfunctor (pullback (r ≫ resM) jM) :=
  formalCompletion (monodromyFreeLeviMap r jP resM jM resMreg h)

end AffineScheme

/-- The full subcategory of `IndCoh` on meromorphic opers `Op^mer_Ǧ` consisting of the objects
`F` with `j^*F ≃ 0`, for `j^*` the restriction to the complement of the monodromy-free locus
(the kernel of `restrictComplement`).
See more: GLC III: Compatibility with parabolic induction, §6.1.6, unnumbered.
Catalogue: rt-con-monodromy-free-completed-subcategory-meromorphic-opers. -/
abbrev monodromyFreeSupported {𝒞 : Type v} [Category.{w} 𝒞] {𝒰 : Type*} [Category 𝒰]
    (restrictComplement : 𝒞 ⥤ 𝒰) : ObjectProperty 𝒞 :=
  restrictComplement.kernel

end AlgebraicGeometry

namespace SSet.SurrogateFactorizationCategory

open ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}} (C : SurrogateFactorizationCategory P V)

/-- The full subcategory (6.9) of `C_z`, on the `Ω(R)^Op`-modules that are supported on the completion
along the monodromy-free locus: the objects `x` whose underlying object `M_T` of
`IndCoh*(Op^mer_Ǧ) ⊗ Rep(M̌)`, for every `T ⊇ z`, lies in `sub T`.  Here `sub T` are the objects of
`IndCoh*((Op^mer_Ǧ)^∧_{mon-free}) ⊗ Rep(M̌)` at `T`, and with an object also all equivalent ones.
See more: GLC III: Compatibility with parabolic induction, §6.1.8, eq. (6.9).
Catalogue: rt-con-full-subcategory-op-modules-supported-monodromy-free-complet. -/
def completedModules (sub : ∀ S : Finset P, Set ((C.oper.obj S).obj _⦋0⦌)) (z : Finset P) :
    Set ((C.carrier.obj z).obj _⦋0⦌) :=
  {x | ∀ (T : Finset P) (h : z ⊆ T), (C.forget.app T).hom.app _ ((C.carrier.ins h).hom.app _ x) ∈ sub T}

end SSet.SurrogateFactorizationCategory
