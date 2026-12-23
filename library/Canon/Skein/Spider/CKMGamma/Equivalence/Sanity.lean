/-
Tests of equivalences of pivotal categories from the spider onto `Rep(SL_n)`.
-/
import Canon.Lemmas.Export.QuantumGroup.Pivotal
import Canon.Lemmas.FurtherTheory.CKMSemilinear
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.WebCategory.CKM.ModelGamma
import Canon.Lemmas.WebCategory.CKM.Pivotal
import Canon.Lemmas.WebCategory.CKM.RealizedWords
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.CKMGamma.Equivalence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of pivotal equivalences from the spider

The model functor of two colours is one; for a functor of CKM type the notion says full and
faithful, and in general it fixes the essential image.  The constant functor at the trivial
representation is a monoidal functor that is none, and so are, for `SL_1`, the functor that acts
on scalars by an automorphism of the field other than the identity and, for `SL_2`, the linear
monoidal functor that forgets the action.  The element `K_{2ρ}` squares the antipode.
-/

namespace Skein.CKM.EquivalenceTest

open CategoryTheory MonoidalCategory QuantumGroup
open QuantumGroup.exteriorPower QuantumGroup.ExteriorWebs

noncomputable section

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- Representations of `U_q(sl_n)`. -/
abbrev Rep (n : ℕ) (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :=
  Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))

/-- Such an equivalence is full and faithful and its essential image is `Rep(SL_n)`. -/
theorem full_faithful_essImage (F : Spider n q ⥤ Rep n q) [F.Monoidal]
    (h : GammaFunctor.IsPivotalEquivalence F) :
    F.Full ∧ F.Faithful ∧ F.essImage = repSLn n q := by
  obtain ⟨⟨h, he⟩, -⟩ := h
  have := he.toIsEquivalence
  refine ⟨Functor.Full.of_iso ((repSLn n q).liftCompιIso F h),
    Functor.Faithful.of_iso ((repSLn n q).liftCompιIso F h), ?_⟩
  ext Y
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨s, ⟨f⟩⟩ := h X
    exact ⟨s, ⟨e.symm ≪≫ f⟩⟩
  · intro hY
    exact ⟨((repSLn n q).lift F h).objPreimage ⟨Y, hY⟩,
      ⟨(repSLn n q).ι.mapIso (((repSLn n q).lift F h).objObjPreimageIso ⟨Y, hY⟩)⟩⟩

/-- For a functor of CKM type the notion says full and faithful: its values on the four caps and
cups make it pivotal. -/
theorem iff_full_faithful (Γ : GammaFunctor n q) :
    GammaFunctor.IsPivotalEquivalence Γ.functor ↔ Γ.functor.Full ∧ Γ.functor.Faithful :=
  ⟨fun h => ⟨(full_faithful_essImage _ h).1, (full_faithful_essImage _ h).2.1⟩,
    fun h => Γ.isPivotalEquivalence h.1 h.2⟩

/-- Two colours: the spider is equivalent to `Rep(SL_2)` as a pivotal category. -/
theorem isPivotalEquivalence_two :
    GammaFunctor.IsPivotalEquivalence (modelGamma (n := 2) (genericParameter ℂ)).functor :=
  let q := genericParameter ℂ
  (modelGamma (n := 2) q).isPivotalEquivalence
    (full_of_natural (realization q) Nat.one_lt_two (Iso.refl _) (fun _ => toWedge_single ..)
      (isRealizable_piece q) (modelRel q) (eq_zero_of_zpow_eq_one q))
    (faithful_of_realization (realization q) (eq_zero_of_zpow_eq_one q) (isRealizable_piece q)
      (modelRel q) Nat.one_lt_two)

variable (n q) in
/-- The constant functor at the trivial representation. -/
def unitFunctor : Spider n q ⥤ Rep n q :=
  (Functor.const _).obj (𝟙_ (Rep n q))

/-- The constant functor at the trivial representation is monoidal. -/
instance : (unitFunctor n q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ _
      μIso_hom_natural_left := fun _ _ => by simp [unitFunctor]
      μIso_hom_natural_right := fun _ _ => by simp [unitFunctor]
      associativity := fun _ _ _ => by simp [unitFunctor, unitors_equal]
      left_unitality := fun _ => by simp [unitFunctor]
      right_unitality := fun _ => by simp [unitFunctor, unitors_equal] }

/-- Two colours: the constant functor is no equivalence onto `Rep(SL_2)`, since the standard
representation is two-dimensional. -/
theorem not_isPivotalEquivalence_unit :
    ¬ GammaFunctor.IsPivotalEquivalence (unitFunctor 2 q) := fun hF => by
  obtain ⟨⟨h, he⟩, -⟩ := hF
  have := he.toIsEquivalence
  let k : Label 2 := ⟨1, by omega, by omega⟩
  have hk : repSLn 2 q (exteriorPower 2 q 1) :=
    ⟨[upward k], ⟨(ρ_ _).symm ≪≫ whiskerRightIso
      (eqToIso (show exteriorPower 2 q 1 = strandRep 2 q (upward k) from (if_pos rfl).symm)) _⟩⟩
  let e := (repSLn 2 q).ι.mapIso
    (((repSLn 2 q).lift (unitFunctor 2 q) h).objObjPreimageIso ⟨_, hk⟩)
  have hd : Module.finrank K K = Module.finrank K (exteriorPower.Subsets 2 1 →₀ K) :=
    LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap e.hom.1 e.inv.1
      (congrArg Subtype.val e.inv_hom_id) (congrArg Subtype.val e.hom_inv_id))
  simp [exteriorPower.Subsets, Fintype.card_finset_len] at hd

/-- No colours: the functor that acts on scalars by an automorphism of the field other than the
identity is, as a functor of categories, an equivalence onto `Rep(SL_1)`, and is none of linear
categories. -/
theorem not_isPivotalEquivalence_semilinear {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
    (σ : K ≃+* K) {c : K} (hc : σ c ≠ c) :
    ¬ GammaFunctor.IsPivotalEquivalence (FurtherTheory.CKMSemilinear.twist q σ.toRingHom) :=
  fun ⟨⟨_, h⟩, _⟩ => FurtherTheory.CKMSemilinear.not_linear_twist σ.toRingHom hc h.linear

/-- Two colours: `K_{2ρ}` multiplies the vector of the first letter by `q`, that of the second
by `q⁻¹`. -/
theorem K_twoRho_two :
    rep 2 1 q Fact.out (Uq.K K q (RootDatum.rootLattice (glCartan 2)) (glCartan 2).twoRho)
        (Finsupp.single ⟨{0}, by decide⟩ 1) = Finsupp.single ⟨{0}, by decide⟩ (q : K) ∧
      rep 2 1 q Fact.out (Uq.K K q (RootDatum.rootLattice (glCartan 2)) (glCartan 2).twoRho)
        (Finsupp.single ⟨{1}, by decide⟩ 1) =
          Finsupp.single ⟨{1}, by decide⟩ ((q⁻¹ : Kˣ) : K) := by
  have h0 : cross ({0} : Finset (Fin 2)) {0}ᶜ = 1 := by decide
  have h1 : cross ({1} : Finset (Fin 2)) {1}ᶜ = 0 := by decide
  rw [rep_K_twoRho, rep_K_twoRho, pivotValue, pivotValue, h0, h1]
  norm_num

/-- Acting on the space of a representation through the counit. -/
def forgetAction : Rep n q ⥤ Rep n q where
  obj V :=
    { V := V.V
      ρ := (Algebra.ofId K (Module.End K V.V)).comp (Bialgebra.counitAlgHom K _) }
  map f := ⟨f.1, fun a => LinearMap.ext fun v => f.1.map_smul _ v⟩

open scoped Coalgebra in
omit [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] in
/-- On a tensor product the coproduct followed by the two counits is the counit. -/
theorem tensorRep_counit {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a : Uq K q (RootDatum.rootLattice (glCartan n))) :
    Hopf.tensorRep ((Algebra.ofId K (Module.End K V)).comp (Bialgebra.counitAlgHom K _))
        ((Algebra.ofId K (Module.End K W)).comp (Bialgebra.counitAlgHom K _)) a =
      (Coalgebra.counit (R := K) a) • 1 := by
  let r := ℛ K a
  have h : ∑ i ∈ r.index, Coalgebra.counit (R := K) (r.left i) *
      Coalgebra.counit (R := K) (r.right i) = Coalgebra.counit a := by
    simpa using congrArg (Coalgebra.counit (R := K)) (Coalgebra.sum_counit_smul r)
  refine TensorProduct.ext' fun v w => ?_
  simp [Hopf.tensorRep, ← r.eq, ← h, Module.endTensorEndAlgHom_apply, Finset.sum_smul,
    Algebra.ofId_apply, Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_smul,
    Bialgebra.counitAlgHom_apply, mul_comm]

/-- Forgetting the action is monoidal. -/
instance : (forgetAction (n := n) (q := q)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl K K) fun _ =>
        LinearMap.ext fun _ => rfl
      μIso := fun V W => Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl K (TensorProduct K V.V W.V)) fun a =>
        LinearMap.ext fun x => LinearMap.congr_fun (tensorRep_counit a) x
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => Subtype.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl) }

/-- Forgetting the action is additive. -/
instance : (forgetAction (n := n) (q := q)).Additive := ⟨rfl⟩

/-- Forgetting the action is linear. -/
instance : (forgetAction (n := n) (q := q)).Linear K := ⟨fun _ _ => rfl⟩

/-- Two colours: the linear monoidal functor that forgets the action is no equivalence, since it
would be full, while the endomorphisms of the strand commute with `K_{2ρ}`. -/
theorem not_isPivotalEquivalence_forget :
    ¬ GammaFunctor.IsPivotalEquivalence ((modelGamma (n := 2) q).functor ⋙ forgetAction) :=
  fun hF => by
  have hfull := (full_faithful_essImage _ hF).1
  let Γ := modelGamma (n := 2) q
  let k : Label 2 := ⟨1, by omega, by omega⟩
  let S : Subsets 2 1 := ⟨{0}, by decide⟩
  let T : Subsets 2 1 := ⟨{1}, by decide⟩
  let e := Γ.upIso k
  let φ : (exteriorPower 2 q 1).V →ₗ[K] (exteriorPower 2 q 1).V :=
    Finsupp.lmapDomain K K fun _ => T
  let f : (Γ.functor ⋙ forgetAction).obj (Spider.up q k) ⟶
      (Γ.functor ⋙ forgetAction).obj (Spider.up q k) :=
    ⟨e.inv.1 ∘ₗ φ ∘ₗ e.hom.1, fun a => LinearMap.ext fun v =>
      (e.inv.1 ∘ₗ φ ∘ₗ e.hom.1).map_smul (Bialgebra.counitAlgHom K _ a) v⟩
  obtain ⟨g, hg⟩ := (Γ.functor ⋙ forgetAction).map_surjective f
  have hgf : (Γ.functor.map g).1 = e.inv.1 ∘ₗ φ ∘ₗ e.hom.1 := congrArg Subtype.val hg
  have hcomm : (e.inv ≫ Γ.functor.map g ≫ e.hom).1 = φ := by
    refine LinearMap.ext fun v => ?_
    change e.hom.1 ((Γ.functor.map g).1 (e.inv.1 v)) = φ v
    rw [hgf]
    change e.hom.1 (e.inv.1 (φ (e.hom.1 (e.inv.1 v)))) = φ v
    have he : ∀ w, e.hom.1 (e.inv.1 w) = w :=
      LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id)
    rw [he, he]
  have h := LinearMap.congr_fun ((e.inv ≫ Γ.functor.map g ≫ e.hom).2
    (Uq.K K q (RootDatum.rootLattice (glCartan 2)) (glCartan 2).twoRho)) (Finsupp.single S 1)
  rw [hcomm] at h
  change φ (rep 2 1 q Fact.out _ (Finsupp.single S 1)) =
    rep 2 1 q Fact.out _ (φ (Finsupp.single S 1)) at h
  have hφ : ∀ c : K, φ (Finsupp.single S c) = Finsupp.single T c := fun c =>
    Finsupp.mapDomain_single
  rw [K_twoRho_two.1, hφ, hφ, K_twoRho_two.2] at h
  have hq : (q : K) = ((q⁻¹ : Kˣ) : K) := Finsupp.single_injective T h
  exact (Fact.out : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) 2 two_ne_zero (by
    rw [pow_two]; nth_rewrite 1 [Units.ext hq]; exact inv_mul_cancel q)

omit [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] in
/-- The pivot is one: conjugation by `K_{2ρ}` is the square of the antipode. -/
theorem antipode_antipode_eq_conj (x : Uq K q (RootDatum.rootLattice (glCartan n))) :
    HopfAlgebra.antipode K (HopfAlgebra.antipode K x) =
      Uq.K K q _ (glCartan n).twoRho * x * Uq.K K q _ (-(glCartan n).twoRho) :=
  Export.Uq.antipode_antipode_eq_conj
    (fun i => Export.pairing_twoRho (CartanDatum.isFiniteType_typeA (n - 1)) i) x


end

end Skein.CKM.EquivalenceTest

namespace FurtherTheory.LinearEquivalenceTest

open CategoryTheory

noncomputable section

variable {K : Type} [Semiring K] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Preadditive D] [Linear K C] [Linear K D]

/-- Such a functor is additive, linear, full and faithful, and its essential image is the whole
subcategory, when this is closed under isomorphism; and conversely. -/
theorem iff_linear_fullyFaithful (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (F : C ⥤ D)
    (h : ∀ X, P (F.obj X)) :
    IsLinearEquivalenceOnto K P F h ↔
      F.Additive ∧ F.Linear K ∧ F.Full ∧ F.Faithful ∧ F.essImage = P := by
  constructor
  · intro e
    have := e.toIsEquivalence
    refine ⟨e.additive, e.linear, Functor.Full.of_iso (P.liftCompιIso F h),
      Functor.Faithful.of_iso (P.liftCompιIso F h), ?_⟩
    ext Y
    exact ⟨fun ⟨X, ⟨f⟩⟩ => P.prop_of_iso f (h X), fun hY => ⟨(P.lift F h).objPreimage ⟨Y, hY⟩,
      ⟨P.ι.mapIso ((P.lift F h).objObjPreimageIso ⟨Y, hY⟩)⟩⟩⟩
  · rintro ⟨_, _, _, _, he⟩
    refine { toIsEquivalence := { essSurj := ⟨fun Y => ?_⟩ } }
    have hY : F.essImage Y.obj := he ▸ Y.property
    exact ⟨hY.witness, ⟨P.isoMk hY.getIso⟩⟩

/-- The identity is a linear equivalence onto all modules. -/
theorem isLinearEquivalenceOnto_id :
    IsLinearEquivalenceOnto ℚ ⊤ (𝟭 (ModuleCat.{0} ℚ)) (fun _ => trivial) :=
  { toIsEquivalence := { essSurj := ⟨fun Y => ⟨Y.obj, ⟨Iso.refl _⟩⟩⟩ } }

/-- The constant functor at the zero module. -/
def zeroFunctor : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- The constant functor at the zero module is additive and linear, but is no equivalence. -/
theorem not_isLinearEquivalenceOnto_zero :
    ¬ IsLinearEquivalenceOnto ℚ ⊤ zeroFunctor (fun _ => trivial) := fun e => by
  have := e.toIsEquivalence
  have := Functor.Faithful.of_iso
    ((⊤ : ObjectProperty (ModuleCat.{0} ℚ)).liftCompιIso zeroFunctor fun _ => trivial)
  have h : 𝟙 (ModuleCat.of ℚ ℚ) = 0 :=
    zeroFunctor.map_injective (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℚ))

/-- Two colours: the model functor is a linear equivalence onto `Rep(SL_2)`. -/
theorem isLinearEquivalenceOnto_repSLn :
    ∃ h, IsLinearEquivalenceOnto (RatFunc ℂ) (Skein.CKM.repSLn 2 (QuantumGroup.genericParameter ℂ))
      (Skein.CKM.modelGamma (n := 2) (QuantumGroup.genericParameter ℂ)).functor h :=
  Skein.CKM.EquivalenceTest.isPivotalEquivalence_two.1

end

end FurtherTheory.LinearEquivalenceTest
