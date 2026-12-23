import Canon.RepresentationTheory.GeometricLanglands.Oper.Action.LevelBundle
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the bundles with a formal coordinate and a trivialisation

The points of `M^(R)` over one formal coordinate and one isomorphism class of torsors are one orbit
of the loop group, and the stabiliser of the trivial torsor with its unit section consists of the
loops that extend to the complement of the graph. In particular the constant loops fix it, so the
action is not free.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open scoped LaurentSeries LaurentPolynomial MonObj Polynomial PowerSeries

universe u

namespace ComplementaryLemmas.LevelBundleTests

section Torsor

variable {S : Scheme.{u}} {G U Y T : Over S} [GrpObj G]

/-- The points of a torsor over one point of the base differ by a unique point of the group. -/
theorem existsUnique_lift_act (P : SchemeTorsor G Y) {x y : T ⟶ P.tot}
    (h : x ≫ P.proj = y ≫ P.proj) : ∃! g : T ⟶ G, lift x g ≫ P.act = y := by
  refine ⟨P.isPullback.lift y x h.symm ≫ snd _ _, ?_, fun g hg => ?_⟩
  · have h1 : lift x (P.isPullback.lift y x h.symm ≫ snd _ _) = P.isPullback.lift y x h.symm :=
      CartesianMonoidalCategory.hom_ext _ _
        ((lift_fst _ _).trans (P.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)
    change lift x (P.isPullback.lift y x h.symm ≫ snd _ _) ≫ P.act = y
    rw [h1]
    exact P.isPullback.lift_fst _ _ _
  · have h1 : lift x g = P.isPullback.lift y x h.symm :=
      P.isPullback.hom_ext (hg.trans (P.isPullback.lift_fst _ _ _).symm)
        ((lift_fst _ _).trans (P.isPullback.lift_snd _ _ _).symm)
    rw [← h1, lift_snd]

/-- A point `g` of the group changes the unit section of the trivial torsor to `g⁻¹`. -/
theorem smul_unit [Flat G.hom] [LocallyOfFinitePresentation G.hom] {i : U ⟶ Y} (g : U ⟶ G) :
    g • TrivialisedTorsor.Class.unit G i = (TrivialisedTorsor.ofSection i g⁻¹).toClass := by
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩
  change lift (lift i 1) g⁻¹ ≫ lift (fst (Y ⊗ G) G ≫ fst Y G)
    ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) = lift i g⁻¹
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

end Torsor

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {R : Type u}
  [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {j : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k)) ⟶ X} [IsOpenImmersion j.left]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The loops in `G` are the maps from the punctured disc to `G`. -/
theorem loopSection_bijective : Function.Bijective (loopSection k H (.of k R)) :=
  ⟨fun _ _ h => Units.ext ((Spec.mapMulEquiv (R := k) (S := H) (T := R⸨X⸩)).injective h),
    fun s => ⟨(Units.mapEquiv (Spec.mapMulEquiv (R := k) (S := H) (T := R⸨X⸩))).symm (toUnits s),
      (Spec.mapMulEquiv (R := k) (S := H) (T := R⸨X⸩)).apply_symm_apply s⟩⟩

theorem loopSection_inv (g : LoopGroup k H R) :
    loopSection k H (.of k R) g⁻¹ = (loopSection k H (.of k R) g)⁻¹ :=
  map_inv (MonoidHom.mk' (loopSection k H (.of k R)) (loopSection_mul k H (.of k R))) g

theorem mk_eq_mk_iff {α : formalCoordinates k B R}
    {c d : TrivialisedTorsor.Class ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j α)} : LevelBundle.mk α c = LevelBundle.mk α d ↔ c = d :=
  ⟨fun h => by injection h, fun h => by rw [h]⟩

/-- A loop changes the section over the punctured disc alone. -/
theorem inl_smul (g : LoopGroup k H R) (α : formalCoordinates k B R)
    (c : TrivialisedTorsor.Class ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j α)) :
    (SemidirectProduct.inl g : LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) •
      LevelBundle.mk α c = ⟨α, loopSection k H (.of k R) g • c⟩ := by
  refine (LevelBundle.act_mk g 1 α c).trans ?_
  refine (LevelBundle.mk_eq (c := c) (coordAutSMul_one α) (offCentreHom_ι _) (f' := 𝟙 _)
    (Category.id_comp _) discAut_one (w' := by rw [Category.id_comp, Category.comp_id]) rfl).trans ?_
  rw [TrivialisedTorsor.Class.pullback_id]

/-- **The sections over the punctured disc form a torsor**: two sections `γ'` of isomorphic torsors
differ by a unique loop, once an isomorphism is chosen. -/
theorem existsUnique_loop {α : formalCoordinates k B R}
    (a b : TrivialisedTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j α)) (e : a.torsor ≅ b.torsor) :
    ∃! g : LoopGroup k H R,
      (changeTriv (loopSection k H (.of k R) g) a).triv ≫ e.hom.hom = b.triv := by
  have key : ∀ g : LoopGroup k H R,
      (changeTriv (loopSection k H (.of k R) g) a).triv ≫ e.hom.hom =
        lift (a.triv ≫ e.hom.hom) (loopSection k H (.of k R) g⁻¹) ≫ b.torsor.act := fun g => by
    change (lift a.triv (loopSection k H (.of k R) g)⁻¹ ≫ a.torsor.act) ≫ e.hom.hom = _
    rw [Category.assoc, e.hom.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, loopSection_inv]
  have h : (a.triv ≫ e.hom.hom) ≫ b.torsor.proj = b.triv ≫ b.torsor.proj := by
    rw [Category.assoc, e.hom.hom_proj, a.triv_proj, b.triv_proj]
  obtain ⟨s, hs, hu⟩ := existsUnique_lift_act b.torsor h
  obtain ⟨g, rfl⟩ := loopSection_bijective.surjective s
  refine ⟨g⁻¹, (key _).trans (by rw [inv_inv]; exact hs), fun g' hg' => ?_⟩
  exact inv_eq_iff_eq_inv.1 (loopSection_bijective.injective (hu _ ((key g').symm.trans hg')))

/-- **The orbits of the loop group**: two points over one formal coordinate are in one orbit exactly
when their torsors are isomorphic. -/
theorem exists_inl_smul_eq_iff {α : formalCoordinates k B R}
    (a b : TrivialisedTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (puncturedCoordinate j α)) :
    (∃ g : LoopGroup k H R,
      (SemidirectProduct.inl g : LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) •
        LevelBundle.mk α a.toClass = ⟨α, b.toClass⟩) ↔ Nonempty (a.torsor ≅ b.torsor) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e, -⟩ := TrivialisedTorsor.toClass_eq_iff.1
      (mk_eq_mk_iff.1 ((inl_smul g α a.toClass).symm.trans hg))
    exact ⟨e⟩
  · rintro ⟨e⟩
    obtain ⟨g, hg, -⟩ := existsUnique_loop a b e
    exact ⟨g, (inl_smul g α a.toClass).trans
      (mk_eq_mk_iff.2 (TrivialisedTorsor.toClass_eq_iff.2 ⟨e, hg⟩))⟩

section Trivial

variable [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

variable (j H) in
/-- The trivial torsor with its unit section, over a formal coordinate `α`. -/
def trivialPoint (α : formalCoordinates k B R) : LevelBundle R j H :=
  ⟨α, TrivialisedTorsor.Class.unit _ _⟩

/-- Every formal coordinate lies under a point of `M^(R)`. -/
theorem levelBundles_coord_surjective : Function.Surjective (levelBundles R j H).coord :=
  fun α => ⟨trivialPoint j H α, rfl⟩

/-- **The stabiliser of the trivial torsor**: a loop fixes the trivial torsor with its unit section
exactly when it extends to the complement of the graph of the formal coordinate. So the points of
`M^(R)` with a trivial torsor are the loops modulo the maps from this complement to `G`. -/
theorem inl_smul_trivialPoint_eq_iff (g : LoopGroup k H R) (α : formalCoordinates k B R) :
    (SemidirectProduct.inl g : LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) •
      trivialPoint j H α = trivialPoint j H α ↔
      ∃ h : offCentre j α ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
        puncturedCoordinate j α ≫ h = loopSection k H (.of k R) g := by
  rw [trivialPoint, inl_smul, mk_eq_mk_iff, smul_unit]
  refine TrivialisedTorsor.toClass_ofSection_eq_iff.trans (exists_congr fun h => ?_)
  rw [mul_inv_eq_one]

/-- The constant loops, the points of `G(R)`, fix the trivial torsor with its unit section. -/
theorem inl_const_smul_trivialPoint (g : Points k H R) (α : formalCoordinates k B R) :
    (SemidirectProduct.inl (pointsMap k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
        ((Algebra.ofId R R⟦X⟧).restrictScalars k)) g) :
      LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) •
      trivialPoint j H α = trivialPoint j H α := by
  refine (inl_smul_trivialPoint_eq_iff _ α).2
    ⟨offCentreι j α ≫ snd _ _ ≫ algHomEquivSpec g.val.ofConv, ?_⟩
  rw [puncturedCoordinate_ι_assoc, ← Category.assoc, puncturedDiscPoint_snd]
  exact (algHomEquivSpec_comp _ _).symm

end Trivial

/-! ### The multiplicative group on the affine line -/

instance : Algebra.FinitePresentation ℚ ℚ[T;T⁻¹] :=
  Algebra.FinitePresentation.of_finiteType.1 (AddMonoidAlgebra.finiteType_of_fg ℚ ℤ)

instance isSeparated_line :
    IsSeparated ((Spec (CommRingCat.of ℚ[X])).asOver (Spec (CommRingCat.of ℚ))).hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))))

instance isOpenImmersion_id {S : Scheme.{u}} {Y : Over S} : IsOpenImmersion (𝟙 Y : Y ⟶ Y).left :=
  inferInstanceAs (IsOpenImmersion (𝟙 Y.left))

/-- The coordinate `t` at the origin of the affine line over `ℚ`. -/
def lineCoordinate : formalCoordinates ℚ ℚ[X] ℚ :=
  ⟨Polynomial.aeval PowerSeries.X, (Ideal.eq_top_iff_one _).2 (Ideal.subset_span
    ⟨Polynomial.X, by simp⟩)⟩

/-- The point `-1` of the multiplicative group over `ℚ`. -/
def negOne : Points ℚ ℚ[T;T⁻¹] ℚ :=
  (Units.mapEquiv (Spec.mapMulEquiv (R := ℚ) (S := ℚ[T;T⁻¹]) (T := ℚ))).symm (toUnits
    (algHomEquivSpec (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1))))))

theorem negOne_apply_T : negOne.val.ofConv (LaurentPolynomial.T 1) = -1 := by
  have h : negOne.val = WithConv.toConv
      (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1)))) :=
    (Spec.mapMulEquiv (R := ℚ) (S := ℚ[T;T⁻¹]) (T := ℚ)).symm_apply_apply _
  rw [h]
  refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
  simp

/-- The constant loop `-1` is not the unit. -/
theorem pointsMap_negOne_ne_one (f : ℚ →ₐ[ℚ] ℚ⸨X⸩) : pointsMap ℚ ℚ[T;T⁻¹] f negOne ≠ 1 := by
  intro h
  have h1 : f (negOne.val.ofConv (LaurentPolynomial.T 1)) =
      (1 : LoopGroup ℚ ℚ[T;T⁻¹] ℚ).val.ofConv (LaurentPolynomial.T 1) :=
    congrArg (fun g : LoopGroup ℚ ℚ[T;T⁻¹] ℚ => g.val.ofConv (LaurentPolynomial.T 1)) h
  have h2 : (1 : LoopGroup ℚ ℚ[T;T⁻¹] ℚ).val.ofConv (LaurentPolynomial.T 1) = 1 := by
    change algebraMap ℚ ℚ⸨X⸩ (Coalgebra.counit (R := ℚ) (LaurentPolynomial.T (R := ℚ) 1)) = 1
    rw [LaurentPolynomial.counit_T, map_one]
  rw [negOne_apply_T, h2, map_neg, map_one] at h1
  exact (by norm_num : (-1 : ℚ) ≠ 1) (f.toRingHom.injective (by simpa using h1))

/-- **The loop group does not act freely on `M^(R)`**: for the multiplicative group on the affine
line the constant loop `-1` fixes the trivial torsor with its unit section. -/
theorem exists_ne_one_smul_eq : ∃ (X : Over (Spec (CommRingCat.of ℚ))) (_ : IsSeparated X.hom)
    (j : (Spec (CommRingCat.of ℚ[X])).asOver (Spec (CommRingCat.of ℚ)) ⟶ X)
    (_ : IsOpenImmersion j.left) (g : LoopGroup ℚ ℚ[T;T⁻¹] ℚ) (m : (levelBundles ℚ j ℚ[T;T⁻¹]).M),
      g ≠ 1 ∧ (SemidirectProduct.inl g :
        LoopGroup ℚ ℚ[T;T⁻¹] ℚ ⋊[loopAut ℚ ℚ[T;T⁻¹] ℚ] LaurentSeries.coordAut ℚ) • m = m :=
  ⟨_, isSeparated_line, 𝟙 _, isOpenImmersion_id, _, trivialPoint _ _ lineCoordinate,
    pointsMap_negOne_ne_one _, inl_const_smul_trivialPoint negOne lineCoordinate⟩

end ComplementaryLemmas.LevelBundleTests

end
