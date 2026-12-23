import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTowerClosure
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry relativeModules Pseudofunctor

attribute [-instance] CoGrothendieck.categoryStruct

namespace QTowerClosureSanity

section Fibre

variable {Y : Scheme.{u}}

/-- The free sheaf `O_Y^n` as an `O_Y`-module. -/
abbrev freeMod (Y : Scheme.{u}) (n : ℕ) : Y.Modules := SheafOfModules.free (ULift.{u} (Fin n))

/-- `O^0` is the zero sheaf. -/
lemma isZero_freeMod_zero : IsZero (freeMod Y 0) := by
  have h : IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) :=
    IsInitial.isZero (IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => i.down.elim0)
      (fun _ _ => Sigma.hom_ext _ _ fun i => i.down.elim0))
  exact h

/-- The identity of `Y` has dense range. -/
lemma dense_range_id : Dense (Set.range (𝟙 Y : Y ⟶ Y)) := by
  rw [show Set.range (𝟙 Y : Y ⟶ Y) = Set.univ from
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩]
  exact dense_univ

/-- A zero sheaf has subsingleton global sections. -/
lemma subsingleton_of_isZero {N : Y.Modules} (hN : IsZero N) : Subsingleton Γ(N, ⊤) := by
  have hx : ∀ z : Γ(N, ⊤), z = 0 := fun z =>
    congrArg (fun φ : N ⟶ N => (φ.app ⊤).hom z) (hN.eq_of_src (𝟙 N) 0)
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

end Fibre

section Unit

variable {Y Z : Scheme.{u}}

/-- `U ↦ f⁻¹ U` is final (`⊤` is terminal among the opens `V` with `U ≤ f⁻¹ V`). -/
instance opensMap_final (f : Y ⟶ Z) : (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun _ => isConnected_of_isTerminal _
    (IsTerminal.ofUniqueHom (Y := StructuredArrow.mk (Y := ⊤) (homOfLE le_top))
      (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)))⟩

/-- Pushforward is a right adjoint (of pullback). -/
instance pushforward_isRightAdjoint (f : Y ⟶ Z) :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- The structure sheaf `𝒪_Y` as an `𝒪_Y`-module. -/
abbrev unitMod (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- `f^* 𝒪_Z ⟶ 𝒪_Y`, an isomorphism. -/
def pullbackUnitHom (f : Y ⟶ Z) : (Scheme.Modules.pullback f).obj (unitMod Z) ⟶ unitMod Y :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

/-- `f^* 𝒪_Z ⟶ 𝒪_Y` is an isomorphism. -/
instance (f : Y ⟶ Z) : IsIso (pullbackUnitHom f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- `f^* 𝒪_Z ≅ 𝒪_Y`. -/
def pullbackUnitIso (f : Y ⟶ Z) :
    (Scheme.Modules.pullback f).obj (unitMod Z) ≅ unitMod Y :=
  asIso (pullbackUnitHom f)

/-- `𝒪_Y ≅ 𝒪_Y^1`. -/
def unitIsoFreeOne (Y : Scheme.{u}) : unitMod Y ≅ freeMod Y 1 :=
  (coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => unitMod Y)).symm

/-- `𝒪^n` is finitely presented (no relations). -/
theorem isFinitePresentation_freeMod (n : ℕ) :
    SheafOfModules.IsFinitePresentation (R := Y.ringCatSheaf) (freeMod Y n) := by
  let P : SheafOfModules.Presentation (freeMod Y n) :=
    SheafOfModules.presentationOfIsCokernelFree
      (0 : SheafOfModules.free (R := Y.ringCatSheaf) PEmpty.{u + 1} ⟶ _) (𝟙 _) zero_comp
      (CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨P.quasicoherentData.shrink, ?_⟩
  constructor
  intro i
  exact ⟨⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩

/-- `𝒪_Y` is finitely presented. -/
theorem isFinitePresentation_unitMod :
    SheafOfModules.IsFinitePresentation (R := Y.ringCatSheaf) (unitMod Y) :=
  (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso (unitIsoFreeOne Y).symm
    (isFinitePresentation_freeMod 1)

/-- `𝒪_Y` is flat over `Z` along a flat `q : Y → Z`. -/
theorem isFlatOver_unitMod (q : Y ⟶ Z) [AlgebraicGeometry.Flat q] :
    (unitMod Y).IsFlatOver q := by
  intro V W h hV hW
  exact HasRingHomProperty.appLE (P := @AlgebraicGeometry.Flat) (f := q)
    ‹AlgebraicGeometry.Flat q› ⟨V, hV⟩ ⟨W, hW⟩ h

/-- A sheaf isomorphic to `𝒪^n` has generic rank `n`. -/
theorem isGenericallyOfRank_of_iso {n : ℕ} {M : Y.Modules} (e : M ≅ freeMod Y n) :
    M.IsGenericallyOfRank n :=
  ⟨Y, 𝟙 Y, inferInstance, dense_range_id,
    ⟨(Scheme.Modules.restrictFunctorId (X := Y)).app M ≪≫ e⟩⟩

end Unit

section Family

variable {X S : Scheme.{u}} (p : X ⟶ S) {T : Over S}

/-- `𝒪_{X_T} ∈ Coh_1(T)` for `p` flat. -/
theorem isCoh_unitMod [AlgebraicGeometry.Flat p] :
    IsCoh p 1 none (unitMod ((Over.pullback p).obj T).left) :=
  ⟨isFinitePresentation_unitMod, isFlatOver_unitMod _, fun t =>
    ⟨isGenericallyOfRank_of_iso (pullbackUnitIso _ ≪≫ unitIsoFreeOne _), fun _ h => by simp at h⟩⟩

/-- The fibre of the constant family `𝒪_T` at `t` is `𝒪` of the fibre `X_t`. -/
def fibreConstUnitIso (t : T.left) :
    (fibre p t).obj (constFamily p T (unitMod X)) ≅ unitMod ((Over.pullback p).obj (point t)).left :=
  (fibre p t).mapIso (pullbackUnitIso _) ≪≫ pullbackUnitIso _

/-- `𝒪_Y` is not the zero sheaf on a nonempty scheme. -/
theorem not_isZero_unitMod {Y : Scheme.{u}} [Nonempty Y] : ¬ IsZero (unitMod Y) := fun h => by
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  exact not_subsingleton Γ(Y, ⊤) (subsingleton_of_isZero h)

/-- Degenerate twist `Ω = 0`: every point of `Coh'_{k,ex}` lies in `Coh'_k`, for any `X → S` and
`k` (`κ` is a map out of the zero sheaf, injective on every fibre); so `Coh'_k = Coh'_{k,ex}`. -/
theorem mem_injective_of_twist_zero (k : ℕ) (e : CohPairEx p (freeMod X 0) k) :
    CohPairEx.injective p (freeMod X 0) k e := fun t => by
  have hc : IsIso e.obj.left.hom.fiber := e.property.1
  have hB : IsZero ((Scheme.Modules.pullback ((Over.pullback p).map e.obj.left.hom.base).left).obj
      (constFamily p (Over.mk (𝟙 S)) (freeMod X 0))) :=
    Functor.map_isZero _ (Functor.map_isZero _ isZero_freeMod_zero)
  have hA : IsZero e.obj.left.left.fiber := hB.of_iso (@asIso _ _ _ _ e.obj.left.hom.fiber hc)
  exact ⟨fun g h _ => (Functor.map_isZero (fibre p t) hA).eq_of_tgt g h⟩

end Family

section Canonical

variable {R : CommRingCat.{u}} {X : Scheme.{u}} {q : X ⟶ Spec R} (Ωp : Scheme.CanonicalPowers q)

/-- At `k = 1` the source of `κ` is `Ω^0 = 𝒪`: for a point of `Coh'_{1,ex}` the sheaf `κ` maps out
of is the pullback of `𝒪_X` (Laumon's pairs `(L, s : 𝒪 → L)`, Drinfeld's `Bun'_1`). -/
theorem canonical_one_source (e : CohPairEx.canonical Ωp 1) :
    Nonempty (e.obj.left.left.fiber ≅ ((relativeModules q).map e.obj.left.hom.base.op.toLoc).toFunctor.obj
      (constFamily q (Over.mk (𝟙 (Spec R))) (SheafOfModules.unit X.ringCatSheaf))) :=
  haveI : IsIso e.obj.left.hom.fiber := e.property.1
  ⟨asIso e.obj.left.hom.fiber ≪≫ ((relativeModules q).map e.obj.left.hom.base.op.toLoc).toFunctor.mapIso
    ((Scheme.Modules.pullback _).mapIso Ωp.zero)⟩

/-- At `k = 0` the source of `κ` is `Ω^{-1}` (the dual of `Ω`), not `Ω^0 = 𝒪`: for a point of
`Coh'_{0,ex}` the sheaf `κ` maps out of is the pullback of `Ω^{-1}` (no truncation of `k - 1`). -/
theorem canonical_zero_source (e : CohPairEx.canonical Ωp 0) :
    Nonempty (e.obj.left.left.fiber ≅ ((relativeModules q).map e.obj.left.hom.base.op.toLoc).toFunctor.obj
      (constFamily q (Over.mk (𝟙 (Spec R))) (Ωp.line (-1)))) :=
  haveI : IsIso e.obj.left.hom.fiber := e.property.1
  ⟨asIso e.obj.left.hom.fiber⟩

/-- `Coh'_0` (injective `κ`) also has `Ω^{-1}` as the source of `κ`, not `Ω^0 = 𝒪`. -/
theorem canonical_pair_zero_source (e : CohPair.canonical Ωp 0) :
    Nonempty (e.obj.obj.left.left.fiber ≅
      ((relativeModules q).map e.obj.obj.left.hom.base.op.toLoc).toFunctor.obj
        (constFamily q (Over.mk (𝟙 (Spec R))) (Ωp.line (-1)))) :=
  canonical_zero_source Ωp e.obj

end Canonical

/-- `Spec ℚ`. -/
abbrev specQ : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]`. -/
abbrev affineLine : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℚ))

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
abbrev affineLineProj : affineLine ⟶ specQ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- `𝔸¹_ℚ → Spec ℚ` is flat. -/
instance : AlgebraicGeometry.Flat affineLineProj :=
  AlgebraicGeometry.Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The base `T = S = Spec ℚ`. -/
abbrev baseQ : Over specQ := Over.mk (𝟙 specQ)

/-- Every fibre `X_t = 𝔸¹_{κ(t)}` of `𝔸¹_ℚ` over `Spec ℚ` is nonempty. -/
instance fibre_nonempty (t : baseQ.left) : Nonempty ((Over.pullback affineLineProj).obj (point t)).left := by
  let x : (point t).left := (inferInstance : Nonempty (Spec (baseQ.left.residueField t))).some
  let y : affineLine := (inferInstance : Nonempty affineLine).some
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (point t).hom)
    (g := affineLineProj) x y (@Subsingleton.elim (PrimeSpectrum ℚ) inferInstance _ _)
  exact ⟨z⟩

/-- The point `(Spec ℚ, 𝒪)` of `Coh_1`. -/
def unitCohPoint : Substack affineLineProj fun _ M ↦ IsCoh affineLineProj 1 none M :=
  ⟨⟨⟨baseQ, unitMod _⟩⟩, isCoh_unitMod affineLineProj⟩

/-- The point `(𝒪, κ)` of `Coh'_{1,ex}(Spec ℚ)`, `κ : 𝒪|_{X_T} ≅ 𝒪` tautological. -/
def tautPair : CohPairEx affineLineProj (unitMod affineLine) 1 :=
  CohPairEx.mk _ _ _ unitCohPoint (pullbackUnitIso (pullback.snd baseQ.hom affineLineProj)).hom

/-- The point `(𝒪, 0)` of `Coh'_{1,ex}(Spec ℚ)`: the zero map `Ω^0 → 𝒪`. -/
def zeroPair : CohPairEx affineLineProj (unitMod affineLine) 1 :=
  CohPairEx.mk _ _ _ unitCohPoint
    (0 : constFamily affineLineProj baseQ (unitMod affineLine) ⟶
      unitMod ((Over.pullback affineLineProj).obj baseQ).left)

/-- Standard model: `(𝒪, κ)` with `κ : 𝒪 ≅ 𝒪` (the trivial point of `Bun'_1`) is a point of `Coh'_1`
over `𝔸¹_ℚ` (`κ` injective, indeed an isomorphism, on every fibre). -/
theorem tautPair_mem_injective :
    CohPairEx.injective affineLineProj (unitMod affineLine) 1 tautPair := fun t => by
  have h : IsIso tautPair.obj.hom.fiber :=
    IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom ((Cat.Hom.toNatIso
      ((relativeModules affineLineProj).mapId ⟨Opposite.op baseQ⟩)).symm.app (unitMod _)))
  exact (show Mono ((fibre affineLineProj t).mapIso (@asIso _ _ _ _ _ h)).hom from inferInstance)

/-- Non-instance: `(𝒪, 0)` is a point of `Coh'_{1,ex}` but not of `Coh'_1` over `𝔸¹_ℚ`: the zero
map `𝒪 → 𝒪` is not injective on the (nonempty) fibre `𝔸¹_{κ(t)}`. -/
theorem not_zeroPair_mem_injective :
    ¬ CohPairEx.injective affineLineProj (unitMod affineLine) 1 zeroPair := fun h => by
  let t : baseQ.left := (inferInstance : Nonempty specQ).some
  have h0 : (fibre affineLineProj t).map zeroPair.obj.hom.fiber = 0 := by
    have e : (zeroPair.obj.hom.fiber : constFamily affineLineProj baseQ (unitMod affineLine) ⟶
        (Scheme.Modules.pullback ((Over.pullback affineLineProj).map (𝟙 baseQ)).left).obj
          (unitMod ((Over.pullback affineLineProj).obj baseQ).left)) = 0 := zero_comp
    rw [e]
    exact (fibre affineLineProj t).map_zero _ _
  exact @not_isZero_unitMod _ (fibre_nonempty t)
    ((@IsZero.of_mono_eq_zero _ _ _ _ _ _ (h t) h0).of_iso (fibreConstUnitIso affineLineProj t).symm)

end QTowerClosureSanity
