import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.RepresentationTheory.GeometricLanglands.Oper.MonodromyFree.Completion

namespace AlgebraicGeometry.MonodromyFreeCompletionSanity

universe w u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

section Poles

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}
  {D : RanDiskData c} (P : D.PoleData) (Z : DAlgCat c) (R : Type u) [CommRing R] [Algebra k R]

/-- The diagonal point `(x ⊆ x)` of `Ran⊆`. -/
abbrev diag (x : RanPoints (A →ₐ[k] R)) : RanSubsetPoints (A →ₐ[k] R) := ⟨(x, x), fun _ h => h⟩

/-- Degenerate case `x = x'`: `D_x − x` with poles along `x` is `D_x − x`, so the big projection
`L^{mer,reg}_∇(Z)_{x⊆x} → L_∇(Z)_x` is a bijection.
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
theorem restrictBig_diag_bijective (x : RanPoints (A →ₐ[k] R)) :
    Function.Bijective ((P.restrictBig R (diag R x)).mapSections Z) := by
  have key : ∀ {S T U : DAlgCat c} (f : S ⟶ T) (f' : T ⟶ U) (φ : Z.sections S),
      f'.mapSections Z (f.mapSections Z φ) = (f ≫ f').mapSections Z φ :=
    fun _ _ _ => Subtype.ext (RingHom.ext fun _ => rfl)
  have mapId : ∀ {S : DAlgCat c} (φ : Z.sections S), (𝟙 S : S ⟶ S).mapSections Z φ = φ :=
    fun _ => Subtype.ext (RingHom.ext fun _ => rfl)
  have hh : P.localize R (diag R x) ≫ P.restrictBig R (diag R x) = D.puncture R x :=
    (P.polesDisk_universal R (diag R x) _ (D.puncture R x) (D.map_puncture R x)).choose_spec.1
  obtain ⟨g, hg, -⟩ := D.puncturedDisk_universal R x (P.polesDisk R (diag R x))
    (P.localize R (diag R x)) (P.map_localize R (diag R x))
  have h1 : P.restrictBig R (diag R x) ≫ g = 𝟙 _ :=
    (P.polesDisk_universal R (diag R x) _ (P.localize R (diag R x))
      (P.map_localize R (diag R x))).unique (by rw [← Category.assoc, hh, hg])
      (Category.comp_id _)
  have h2 : g ≫ P.restrictBig R (diag R x) = 𝟙 _ :=
    (D.puncturedDisk_universal R x _ (D.puncture R x) (D.map_puncture R x)).unique
      (by rw [← Category.assoc, hg, hh]) (Category.comp_id _)
  refine ⟨fun a b hab => ?_, fun b => ⟨g.mapSections Z b, ?_⟩⟩
  · calc a = (𝟙 _ : P.polesDisk R (diag R x) ⟶ _).mapSections Z a := (mapId a).symm
      _ = (P.restrictBig R (diag R x) ≫ g).mapSections Z a := by rw [h1]
      _ = g.mapSections Z ((P.restrictBig R (diag R x)).mapSections Z a) := (key _ _ _).symm
      _ = g.mapSections Z ((P.restrictBig R (diag R x)).mapSections Z b) := by rw [hab]
      _ = (P.restrictBig R (diag R x) ≫ g).mapSections Z b := key _ _ _
      _ = (𝟙 _ : P.polesDisk R (diag R x) ⟶ _).mapSections Z b := by rw [h1]
      _ = b := mapId b
  · calc (P.restrictBig R (diag R x)).mapSections Z (g.mapSections Z b)
        = (g ≫ P.restrictBig R (diag R x)).mapSections Z b := key _ _ _
      _ = (𝟙 _ : D.puncturedDisk R x ⟶ _).mapSections Z b := by rw [h2]
      _ = b := mapId b

/-- A section regular on `D_{x'}`, viewed in `L^{mer,reg}_∇(Z)_{x⊆x'}`, is sent by `pr_big` to its
restriction to `D_{x'} − x'`, at the point `x'`.
Catalogue: rt-def-factorization-ind-scheme-poles-l-mer-reg-ran. -/
theorem prBig_localize (q : RanSubsetPoints (A →ₐ[k] R)) (σ : Z.sections (D.disk R q.1.2)) :
    P.prBig Z R ⟨q, (P.localize R q).mapSections Z σ⟩ =
      ⟨q.1.2, (D.puncture R q.1.2).mapSections Z σ⟩ := by
  have hle : Ideal.map (D.diskRestrict R q.1.2 ≫ D.puncture R q.1.2).toRingHom
      (ranIdeal q.1.1) = ⊤ :=
    eq_top_iff.2 <| (D.map_puncture R q.1.2).symm.le.trans <| Ideal.map_mono <| by
      classical
      unfold ranIdeal
      rw [← Finset.prod_sdiff (Set.Finite.toFinset_subset_toFinset.2 q.2)]
      exact Ideal.mul_le_right
  have hh : P.localize R q ≫ P.restrictBig R q = D.puncture R q.1.2 :=
    (P.polesDisk_universal R q _ (D.puncture R q.1.2) hle).choose_spec.1
  show (⟨q.1.2, (P.restrictBig R q).mapSections Z ((P.localize R q).mapSections Z σ)⟩ :
    D.horizontalLoops Z R) = _
  have e : (P.restrictBig R q).mapSections Z ((P.localize R q).mapSections Z σ) =
      (P.localize R q ≫ P.restrictBig R q).mapSections Z σ :=
    Subtype.ext (RingHom.ext fun _ => rfl)
  rw [e, hh]

end Poles

section Completion

variable {OpP LSmerP LSregP LSmerM LSregM : AffineScheme.{u}ᵒᵖ ⥤ Type u} (r : OpP ⟶ LSmerP)
  (jP : LSregP ⟶ LSmerP) (resM : LSmerP ⟶ LSmerM) (jM : LSregM ⟶ LSmerM)
  (resMreg : LSregP ⟶ LSregM) (h : jP ≫ resM = resMreg ≫ jM)

/-- `ι` factors through the completion `(Op^{mon-free M̌}_{Ǧ,P̌^-})^∧_{mon-free}`.
Catalogue: rt-def-formal-completion-mon-free. -/
theorem monodromyFreeLeviMap_mem (S : AffineScheme.{u}ᵒᵖ) (z : (pullback r jP).obj S) :
    (AffineScheme.monodromyFreeLeviMap r jP resM jM resMreg h).app S z ∈
      (AffineScheme.monodromyFreeCompletion r jP resM jM resMreg h).obj S := by
  show ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S.unop), IsReduced T.obj → _ ∈ Set.range _
  intro T g _
  exact ⟨(pullback r jP).map g.op z, NatTrans.naturality_apply
    (AffineScheme.monodromyFreeLeviMap r jP resM jM resMreg h) g.op z⟩

/-- On a reduced test scheme `S`, the `S`-points of the completion are those in the image of `ι`.
Catalogue: rt-def-formal-completion-mon-free. -/
theorem monodromyFreeCompletion_obj_of_isReduced (S : AffineScheme.{u}ᵒᵖ)
    (hS : IsReduced S.unop.obj) :
    (AffineScheme.monodromyFreeCompletion r jP resM jM resMreg h).obj S =
      Set.range ((AffineScheme.monodromyFreeLeviMap r jP resM jM resMreg h).app S) := by
  ext y
  refine ⟨fun hy => ?_, ?_⟩
  · have hy' := hy (𝟙 S.unop) hS
    rwa [op_id, Functor.map_id_apply] at hy'
  · rintro ⟨z, rfl⟩
    exact monodromyFreeLeviMap_mem r jP resM jM resMreg h S z

/-- `ι` is the identity on opers and `LS^reg_{P̌^-} → LS^reg_M̌` on regular local systems: its
composites with the two projections of `Op^{mon-free M̌}_{Ǧ,P̌^-}` are `pr_1` and `pr_2 ≫ resMreg`.
Catalogue: rt-def-formal-completion-mon-free. -/
theorem monodromyFreeLeviMap_fst_snd :
    AffineScheme.monodromyFreeLeviMap r jP resM jM resMreg h ≫ pullback.fst _ _ =
        pullback.fst r jP ∧
      AffineScheme.monodromyFreeLeviMap r jP resM jM resMreg h ≫ pullback.snd _ _ =
        pullback.snd r jP ≫ resMreg :=
  ⟨(pullback.lift_fst _ _ _).trans (Category.comp_id _), pullback.lift_snd _ _ _⟩

end Completion

section Supported

variable {𝒞 𝒰 : Type*} [Category 𝒞] [Category 𝒰]

/-- Degenerate case: if the complement is everything (`j^* = id`, empty monodromy-free locus),
only zero objects are supported on the monodromy-free locus.
Catalogue: rt-con-monodromy-free-completed-subcategory-meromorphic-opers. -/
theorem monodromyFreeSupported_id_iff (F : 𝒞) : monodromyFreeSupported (𝟭 𝒞) F ↔ IsZero F :=
  Iff.rfl

/-- Degenerate case: if the complement is empty (every object of its category is zero), every
object is supported on the monodromy-free locus.
Catalogue: rt-con-monodromy-free-completed-subcategory-meromorphic-opers. -/
theorem monodromyFreeSupported_of_isZero (j : 𝒞 ⥤ 𝒰) (hU : ∀ U : 𝒰, IsZero U) (F : 𝒞) :
    monodromyFreeSupported j F :=
  hU _

/-- The subcategory is closed under isomorphisms.
Catalogue: rt-con-monodromy-free-completed-subcategory-meromorphic-opers. -/
theorem monodromyFreeSupported_of_iso (j : 𝒞 ⥤ 𝒰) {F G : 𝒞} (e : F ≅ G)
    (hF : monodromyFreeSupported j F) : monodromyFreeSupported j G :=
  IsZero.of_iso hF (j.mapIso e.symm)

end Supported

section Modules

open SSet ComplementaryLemmas InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}} (C : SurrogateFactorizationCategory P V)
  {sub : ∀ S : Finset P, Set ((C.oper.obj S).obj _⦋0⦌)}

/-- The subcategory (6.9) is stable under the unit insertions `C_z → C_z'` of `C`, if the given
subcategories contain with an object all equivalent ones.
Catalogue: rt-con-full-subcategory-op-modules-supported-monodromy-free-complet. -/
theorem completedModules_ins (hsub : ∀ (S : Finset P) {x y : (C.oper.obj S).obj _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → y ∈ sub S → x ∈ sub S) {z z' : Finset P} (hz : z ⊆ z')
    {x : (C.carrier.obj z).obj _⦋0⦌} (hx : x ∈ C.completedModules sub z) :
    (C.carrier.ins hz).hom.app _ x ∈ C.completedModules sub z' := by
  intro T h
  have hC := C.carrier.isCoCartesianFibration_proj
  have hins {S S' : Finset P} (h : S ⊆ S') :=
    (IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
      (PointFamily.edge (PointFamily.inclusion h))).choose_spec
  have hcomp := IsAssociatedFunctor.areNaturallyEquivalent_comp hC (φ := PointFamily.inclusion hz)
    (ψ := PointFamily.inclusion h) (χ := PointFamily.inclusion (hz.trans h)) rfl (hins hz) (hins h)
    (hins (hz.trans h))
  obtain ⟨e, he⟩ := (hcomp.comp_right (C.forget.app T).hom).exists_edge x
  exact hsub T e he (hx T (hz.trans h))

/-- All modules are supported on everything.
Catalogue: rt-con-full-subcategory-op-modules-supported-monodromy-free-complet. -/
theorem completedModules_univ (z : Finset P) : C.completedModules (fun _ => Set.univ) z = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _

/-- If `sub T` is empty for one `T ⊇ z`, no object of `C_z` lies in (6.9).
Catalogue: rt-con-full-subcategory-op-modules-supported-monodromy-free-complet. -/
theorem completedModules_eq_empty {z T : Finset P} (h : z ⊆ T) (hT : sub T = ∅) :
    C.completedModules sub z = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => (hT ▸ hx T h : _ ∈ (∅ : Set _))

end Modules

end

end AlgebraicGeometry.MonodromyFreeCompletionSanity
