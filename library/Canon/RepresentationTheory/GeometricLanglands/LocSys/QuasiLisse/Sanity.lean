import Canon.RepresentationTheory.GeometricLanglands.LocSys.QuasiLisse
import Canon.AlgebraicGeometry.IndScheme.IndClosed

universe w v u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MicrolocalSheafTheory

noncomputable section

namespace LocSysQuasiLisseSanity

section Adic

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {π : R}

/-- An ℓ-adic sheaf (one stratification for all levels) is levelwise constructible. Catches a
stratification constraining only the reduction `F₀ = F/π` (mod-ℓ in place of ℓ-adic).
Catalogue: rt-def-adic-sheaf. -/
theorem isEtaleConstructible_of_isStratifiedLisse (F : AdicSheaf X.smallEtaleTopology R π)
    (h : F.IsStratifiedLisse) : F.IsEtaleConstructible := by
  obtain ⟨S, hS⟩ := h
  exact fun n => ⟨S, fun s => hS s n⟩

/-- Degenerate case: on the empty scheme every adic sheaf is an ℓ-adic sheaf, for the empty
stratification. Catches a definition demanding a nonempty family of strata.
Catalogue: rt-def-adic-sheaf. -/
theorem isStratifiedLisse_of_isEmpty [IsEmpty X] (F : AdicSheaf X.smallEtaleTopology R π) :
    F.IsStratifiedLisse :=
  ⟨{ ι := Empty, finite := inferInstance, stratum := fun s => s.elim, incl := fun s => s.elim,
     isImmersion := fun s => s.elim, pairwise_disjoint := fun s => s.elim,
     iUnion_eq := Set.eq_univ_of_forall fun x => isEmptyElim x }, fun s => s.elim⟩

/-- `A ×_X X ≅ A` by the first projection. -/
def pullbackIdRightIso {A X : Scheme.{u}} (f : A ⟶ X) : pullback f (𝟙 X) ≅ A where
  hom := pullback.fst f (𝟙 X)
  inv := pullback.lift (𝟙 A) f (by simp)
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition,
      Category.comp_id])
  inv_hom_id := pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change along `𝟙 X` is isomorphic to the identity of `X_et`. -/
def etalePullbackIdIso (X : Scheme.{u}) :
    (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤
      (𝟙 X) : X.Etale ⥤ X.Etale) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A => MorphismProperty.Over.isoMk (pullbackIdRightIso A.hom)
      (pullback.condition.trans (Category.comp_id _)))
    (fun {A B} g => by
      ext
      exact pullback.lift_fst _ _ _)

/-- For `ε : P ≅ 𝟭`, composing with the whiskered `ε` is a bijection
`Hom(F, H) ≃ Hom(F, P^op ⋙ H)`. -/
theorem bijective_whiskerRight_op_comp {C : Type*} [Category C] {D : Type*} [Category D]
    {P : C ⥤ C} (ε : P ≅ 𝟭 C) (F H : Cᵒᵖ ⥤ D) :
    Function.Bijective fun g : F ⟶ H =>
      Functor.whiskerRight (NatTrans.op ε.hom) F ≫ Functor.whiskerLeft P.op g := by
  let e := Functor.isoWhiskerRight (NatIso.op ε) H
  have key : ∀ g : F ⟶ H,
      Functor.whiskerRight (NatTrans.op ε.hom) F ≫ Functor.whiskerLeft P.op g = g ≫ e.hom :=
    fun g => by
      ext U
      dsimp [e]
      exact g.naturality (ε.hom.app U.unop).op
  refine ⟨fun g g' h => ?_, fun ψ => ⟨ψ ≫ e.inv, ?_⟩⟩
  · have h' : g ≫ e.hom = g' ≫ e.hom := by rw [← key, ← key]; exact h
    exact (cancel_mono e.hom).1 h'
  · dsimp only
    rw [key, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- Every étale sheaf is its own étale inverse image along `𝟙 X`. -/
theorem isEtaleInverseImage_id (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    Scheme.IsEtaleInverseImage (𝟙 X) F F
      (Functor.whiskerRight (NatTrans.op (etalePullbackIdIso X).hom) F.obj) := fun H =>
  (bijective_whiskerRight_op_comp (etalePullbackIdIso X) F.obj H.obj).comp
    ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun ψ => ⟨ObjectProperty.homMk ψ, rfl⟩⟩

/-- Characterisation: an ℓ-adic local system (every level locally constant of finite type) is an
ℓ-adic sheaf, for the one-stratum stratification `X` itself. Catches a definition whose strata
must be proper, or which asks more of each stratum than local constancy.
Catalogue: rt-def-adic-sheaf. -/
theorem isStratifiedLisse_of_isLisse (F : AdicSheaf X.smallEtaleTopology R π) (hF : F.IsLisse) :
    F.IsStratifiedLisse :=
  ⟨{ ι := Unit, finite := inferInstance, stratum := fun _ => X, incl := fun _ => 𝟙 X,
     isImmersion := fun _ => inferInstance,
     pairwise_disjoint := fun s t h => (h (Subsingleton.elim s t)).elim,
     iUnion_eq := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩ },
    fun _ n => ⟨F.level n, _, isEtaleInverseImage_id (F.level n), hF n⟩⟩

end Adic

section Lisse

/-- A zero object is compact. -/
theorem isHomCoproductCompact_of_isZero {C : Type u} [Category.{v} C] [Preadditive C] {F : C}
    (hF : IsZero F) : IsHomCoproductCompact F := by
  intro ι _ Y _
  exact ⟨fun a b _ => DFinsupp.ext fun i => hF.eq_of_src _ _, fun y => ⟨0, hF.eq_of_src _ _⟩⟩

/-- An object of a full subcategory is zero when it is zero there. -/
theorem isZero_obj_of_isZero {C : Type u} [Category.{v} C] [Preadditive C] (Q : ObjectProperty C)
    {Y : Q.FullSubcategory} (h : IsZero Y) : IsZero Y.obj := by
  exact Q.ι.map_isZero h

section Cohomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)

/-- The cohomology objects `H^n(F) = (τ^{≥n} τ^{≤n} F)[n]` lie in the heart, for every object `F`
of a triangulated category with a t-structure and every `n` (Mathlib's `IsLE` instance for
`τ^{≥n} τ^{≤n} F` needs the octahedral axiom). Catches the unshifted `τ^{≥n} τ^{≤n} F`, which
lies in degree `n`, not `0`.
Catalogue: rt-def-local-system-3. -/
theorem heart_cohomologyObj [IsTriangulated C] (n : ℤ) (F : C) :
    t.heart (t.cohomologyObj n F) :=
  (t.mem_heart_iff _).2 ⟨t.isLE_shift _ n n 0, t.isGE_shift _ n n 0⟩

end Cohomology

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k) (X : Over (Spec (.of k)))
  (t : Triangulated.TStructure (P.Shv X)) [MonoidalCategory (P.Shv X)]

/-- Degenerate case: the zero sheaf (the local system of rank `0`) lies in `Lisse(X)^♥`. Catches a
heart condition that misses `0`, or a dual required to be the unit.
Catalogue: rt-def-local-system-heart. -/
theorem lisseHeart_of_isZero {F : P.Shv X} (hF : IsZero F) : P.lisseHeart X t F := by
  have h0 : IsZero ((t.truncGELE 0 0).obj F) := Functor.map_isZero _ hF
  have hh : t.heart ((t.truncGELE 0 0).obj F) :=
    (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  exact ⟨isHomCoproductCompact_of_isZero hF, t.heart.prop_of_iso (h0.iso hF) hh, F,
    isHomCoproductCompact_of_isZero hF,
    ⟨{ coevaluation' := 0, evaluation' := 0
       coevaluation_evaluation' := (hF.of_iso (ρ_ F)).eq_of_src _ _
       evaluation_coevaluation' := (hF.of_iso (λ_ F)).eq_of_src _ _ }⟩⟩

/-- Non-instance: `F` and `F[1]` both lie in `Lisse(X)^♥` only for `F = 0`. Catches a definition
dropping half of the heart condition (e.g. only `F ∈ Shv^{≤0}`).
Catalogue: rt-def-local-system-heart. -/
theorem isZero_of_lisseHeart_shift {F : P.Shv X} (hF : P.lisseHeart X t F)
    (h1 : P.lisseHeart X t (F⟦(1 : ℤ)⟧)) : IsZero F := by
  have hle : t.IsLE F 0 := ((t.mem_heart_iff F).1 hF.2.1).1
  have hge' : t.IsGE (F⟦(1 : ℤ)⟧) 0 := ((t.mem_heart_iff _).1 h1.2.1).2
  have hge : t.IsGE F 1 := (t.isGE_shift_iff F 1 1 0).1 hge'
  exact t.isZero F 0 1

/-- Characterisation, easiest instance: a lisse sheaf `F` is dualizable, with a constructible dual
`F^∨` such that `Hom(F^∨ ⊗ Y, Z) ≃ Hom(Y, F ⊗ Z)`. Catches the definition without dualizability
(all constructible heart objects).
Catalogue: rt-def-local-system-heart. -/
theorem exists_tensorLeftHomEquiv {F : P.Shv X} (hF : P.lisseHeart X t F) :
    ∃ F' : P.Shv X, IsHomCoproductCompact F' ∧
      ∀ Y Z : P.Shv X, Nonempty ((F' ⊗ Y ⟶ Z) ≃ (Y ⟶ F ⊗ Z)) := by
  obtain ⟨-, -, G, hG, ⟨e⟩⟩ := hF
  let := e
  exact ⟨G, hG, fun Y Z => ⟨tensorLeftHomEquiv Y F G Z⟩⟩

/-- Test (rank one: the constant sheaf is the `⊗*`-unit): if the unit is constructible and lies
in the heart of `t`, it lies in `Lisse(X)^♥`, as its own dual. Catches a definition asking for a
dual that is not a right dual in the monoidal sense, or a heart condition the unit cannot meet.
Catalogue: rt-def-local-system-heart. -/
theorem unit_mem_lisseHeart (h1 : IsHomCoproductCompact (𝟙_ (P.Shv X)))
    (h2 : t.heart (𝟙_ (P.Shv X))) : P.lisseHeart X t (𝟙_ (P.Shv X)) :=
  ⟨h1, h2, 𝟙_ _, h1, ⟨inferInstance⟩⟩

/-- Degenerate case: the zero sheaf lies in `Lisse(X)`. Catches a definition no object satisfies
(e.g. demanding `H^n(F) ≠ 0`).
Catalogue: rt-def-local-system-3. -/
theorem lisseByCohomology_of_isZero {F : P.Shv X} (hF : IsZero F) :
    P.lisseByCohomology X t F :=
  ⟨isHomCoproductCompact_of_isZero hF, fun n => lisseHeart_of_isZero P X t
    (Functor.map_isZero (shiftFunctor _ n) (Functor.map_isZero (t.truncGELE n n) hF))⟩

/-- `Lisse(X)^♥ ⊆ QLisse(X)^♥`: a lisse sheaf is the colimit of a diagram over the point
(a filtered category). Catches a notion of ⸢filtered colimit⸣ excluding the trivial one.
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
theorem qlisseHeart_of_lisseHeart {F : P.Shv X} (hF : P.lisseHeart X t F) :
    P.qlisseHeart X t F := by
  refine ⟨hF.2.1, Discrete PUnit.{v + 1}, inferInstance, inferInstance,
    Functor.fromPUnit ⟨F, hF.2.1⟩, ⟨⟨F, hF.2.1⟩, 𝟙 _⟩, fun _ => hF, ⟨?_⟩, ⟨Iso.refl _⟩⟩
  exact
    { desc := fun s => s.ι.app ⟨⟨⟩⟩
      fac := fun s j => by rcases j with ⟨⟨⟩⟩; simp
      uniq := fun s m hm => by simpa using hm ⟨⟨⟩⟩ }

/-- Non-instance: if `Lisse(X)^♥` contains only zero objects, so does `QLisse(X)^♥` (a colimit of
zero objects is zero). Catches `QLisse(X)^♥` taken to be the whole heart (colimits of arbitrary
heart objects).
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
theorem isZero_of_qlisseHeart (h : ∀ G, P.lisseHeart X t G → IsZero G) {F : P.Shv X}
    (hF : P.qlisseHeart X t F) : IsZero F := by
  obtain ⟨hF, J, _, _, D, c, hD, ⟨hc⟩, ⟨e⟩⟩ := hF
  have hpt : IsZero c.pt := by
    rw [IsZero.iff_id_eq_zero]
    refine hc.hom_ext fun j => ?_
    exact (IsZero.of_full_of_faithful_of_isZero t.heart.ι _ (h _ (hD j))).eq_of_src _ _
  exact isZero_obj_of_isZero t.heart (Y := ⟨F, hF⟩) (hpt.of_iso e.symm)

/-- `Lisse(X) ⊆ QLisse(X)`. Catches `QLisse(X)` confused with its heart `QLisse(X)^♥` (which
misses the shifted lisse sheaves).
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
theorem qlisse_of_lisseByCohomology {F : P.Shv X} (hF : P.lisseByCohomology X t F) :
    P.qlisse X t F :=
  fun n => qlisseHeart_of_lisseHeart P X t (hF.2 n)

/-- Degenerate case: the zero sheaf is quasi-lisse.
Catalogue: rt-def-qlisse-central-category-quasi-lisse-sheaves. -/
theorem qlisse_of_isZero {F : P.Shv X} (hF : IsZero F) : P.qlisse X t F :=
  qlisse_of_lisseByCohomology P X t (lisseByCohomology_of_isZero P X t hF)

/-- Non-instance: the zero sheaf is not irreducible. Catches a definition
without ⸢nonzero⸣.
Catalogue: rt-def-irreducible-local-system. -/
theorem not_irreducibleLisse_of_isZero {F : P.Shv X} (hF : IsZero F) :
    ¬ P.irreducibleLisse X t F := by
  rintro ⟨h, hs⟩
  exact Simple.not_isZero (⟨F, h⟩ : (P.lisseHeart X t).FullSubcategory)
    (IsZero.of_full_of_faithful_of_isZero (P.lisseHeart X t).ι ⟨F, h⟩ hF)

/-- Non-instance (the direct-sum case): a lisse sheaf with a nonzero proper lisse direct
summand `G` (`i : G ⟶ F`, `r ≫`-retraction, `i` not an isomorphism) is not irreducible. Catches
⸢irreducible⸣ read as ⸢nonzero lisse⸣.
Catalogue: rt-def-irreducible-local-system. -/
theorem not_irreducibleLisse_of_retract {F G : P.Shv X} (hG : P.lisseHeart X t G)
    (i : G ⟶ F) (r : F ⟶ G) (hir : i ≫ r = 𝟙 G) (hG0 : ¬ IsZero G) (hi : ¬ IsIso i) :
    ¬ P.irreducibleLisse X t F := by
  rintro ⟨hF, hs⟩
  let i' : (⟨G, hG⟩ : (P.lisseHeart X t).FullSubcategory) ⟶ ⟨F, hF⟩ := ObjectProperty.homMk i
  let r' : (⟨F, hF⟩ : (P.lisseHeart X t).FullSubcategory) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk r
  have hir' : i' ≫ r' = 𝟙 _ := ObjectProperty.hom_ext (P.lisseHeart X t) hir
  have : IsSplitMono i' := ⟨Nonempty.intro ⟨r', hir'⟩⟩
  have hne : i' ≠ 0 := fun h0 => hG0 <| isZero_obj_of_isZero (P.lisseHeart X t)
    (Y := ⟨G, hG⟩) (by rw [IsZero.iff_id_eq_zero, ← hir', h0, zero_comp])
  have : IsIso i' := isIso_of_mono_of_nonzero hne
  exact hi (Functor.map_isIso (P.lisseHeart X t).ι i')

end Lisse

section Loc

open CartesianMonoidalCategory ZeroObject

/-- For the empty set `I` the power `X^I` is the point `Spec k`.
Catalogue: rt-not-loc-category-q-local-systems-x-i. -/
theorem nonempty_power_empty_iso {k : Type u} [Field k] (X : Over (Spec (.of k))) :
    Nonempty ((∏ᶜ fun _ : Empty => X) ≅ 𝟙_ (Over (Spec (.of k)))) :=
  ⟨{ hom := toUnit _
     inv := Pi.lift fun i => i.elim
     hom_inv_id := Pi.hom_ext _ _ fun i => i.elim
     inv_hom_id := toUnit_unique _ _ }⟩

/-- Degenerate case: `Loc(X^I)` is nonempty: it contains the zero local system.
Catalogue: rt-not-loc-category-q-local-systems-x-i. -/
theorem nonempty_loc {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)
    (X : Over (Spec (.of k))) (I : Type) [Finite I]
    (t : Triangulated.TStructure (P.Shv (∏ᶜ fun _ : I => X)))
    [MonoidalCategory (P.Shv (∏ᶜ fun _ : I => X))] : Nonempty (P.Loc X I t) :=
  ⟨⟨0, lisseHeart_of_isZero P _ t (isZero_zero _)⟩⟩

end Loc

section Schurian

variable (k G : Type*) [Field k] [Monoid G]

/-- The trivial one-dimensional representation is simple: every endomorphism of `k` is a scalar.
Catches a definition asking for scalars among *all* maps of a larger space, or one nothing meets.
Catalogue: rt-def-simple-object-5. -/
theorem isSchurian_trivial : (Representation.trivial k G k).IsSchurian := by
  refine ⟨inferInstance, fun f _ => ⟨f 1, LinearMap.ext fun x => ?_⟩⟩
  have h := f.map_smul x 1
  simp only [smul_eq_mul, mul_one] at h
  simp [h, mul_comm]

/-- Degenerate case: the zero representation is not simple. Catches the definition without
`V ≠ 0` (under which `0` has only scalar endomorphisms).
Catalogue: rt-def-simple-object-5. -/
theorem not_isSchurian_zero : ¬ (Representation.trivial k G PUnit.{1}).IsSchurian :=
  fun h => not_nontrivial PUnit h.1

/-- A nontrivial direct sum is not simple: on the trivial representation `k ⊕ k` the
projection onto the first summand is an endomorphism that is not a scalar. Catches a definition
testing only injective or only bijective endomorphisms.
Catalogue: rt-def-simple-object-5. -/
theorem not_isSchurian_trivial_prod : ¬ (Representation.trivial k G (k × k)).IsSchurian := by
  rintro ⟨-, h⟩
  obtain ⟨c, hc⟩ := h (LinearMap.inl k k k ∘ₗ LinearMap.fst k k k) (fun g => by
    ext <;> simp)
  have h1 : (1 : k) = c := by simpa using congrArg (fun φ => (φ ((1 : k), (0 : k))).1) hc
  have h2 : (0 : k) = c := by simpa using congrArg (fun φ => (φ ((0 : k), (1 : k))).2) hc
  exact one_ne_zero (h1.trans h2.symm)

end Schurian

end LocSysQuasiLisseSanity
