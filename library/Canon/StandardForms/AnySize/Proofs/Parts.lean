import Canon.Lemmas.CobordismProgram.CalabiYau.FullSubspace
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Parts of constructions on large targets which small pieces decide

A property of the vertices of a space cuts out the full simplicial subset on them.  Let a natural
map between constructions with small support be, at the lift of every small symmetric monoidal
complete target, a weak equivalence onto the vertices with a property.  If maps of targets carry
the property to one at a large target, and each vertex with it there has it already in the pieces
above some small subdiagram, then the map is a weak equivalence onto the vertices with the
property at the large target.

## Main definitions

* `StandardForms.AnySize.fullOn B P`: the full simplicial subset on the vertices with a property.

## Main results

* `StandardForms.AnySize.HasSmallSupport.exists_equivalence_fullOn`
* `StandardForms.AnySize.exists_equivalence_fullOn_lift`: the hypothesis at lifts from small spaces.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

/-- The full simplicial subset of `B` on the vertices with the property `P`. -/
def fullOn (B : SSet.{w}) (P : B _⦋0⦌ → Prop) : B.Subcomplex where
  obj L := {s | ∀ v : ⦋0⦌ ⟶ L.unop, P (B.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

section FullOn

variable {A B B' : SSet.{w}} {P : B _⦋0⦌ → Prop} {P' : B' _⦋0⦌ → Prop}

/-- A map to `B` whose values at vertices have the property lies in the full subset on them. -/
theorem range_le_fullOn (f : A ⟶ B) (h : ∀ a, P (f.app (op ⦋0⦌) a)) :
    SSet.Subcomplex.range f ≤ fullOn B P := by
  rintro L _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply f]
  exact h _

/-- A vertex of the full subset has the property. -/
theorem fullOn_ι_app (a : (fullOn B P : SSet.{w}) _⦋0⦌) : P ((fullOn B P).ι.app (op ⦋0⦌) a) := by
  have h := a.2 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id] at h

/-- The full subset of a Kan complex on a union of path components is a Kan complex. -/
theorem kanComplex_fullOn [SSet.KanComplex B]
    (hP : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → (P x ↔ P y)) :
    SSet.KanComplex (fullOn B P : SSet.{w}) :=
  SSet.Subcomplex.kanComplex_of_forall_vertices _ P (fun _ _ => Iff.rfl) hP

/-- A map which keeps the property, on the full subsets. -/
def fullOnMap (g : B ⟶ B') (h : ∀ b, P b → P' (g.app (op ⦋0⦌) b)) :
    (fullOn B P : SSet.{w}) ⟶ (fullOn B' P' : SSet.{w}) :=
  SSet.Subcomplex.lift ((fullOn B P).ι ≫ g)
    (range_le_fullOn ((fullOn B P).ι ≫ g) fun a => h _ (fullOn_ι_app a))

/-- The map on full subsets lies over the map. -/
theorem fullOnMap_ι (g : B ⟶ B') (h : ∀ b, P b → P' (g.app (op ⦋0⦌) b)) :
    fullOnMap g h ≫ (fullOn B' P').ι = (fullOn B P).ι ≫ g :=
  SSet.Subcomplex.lift_ι _ _

/-- **Lifted equivalences onto parts**: a map in a larger universe which is the lift of a weak
equivalence onto the vertices with a property is a weak equivalence onto the vertices with the
lifted property. -/
theorem exists_equivalence_fullOn_lift {A₀ B₀ : SSet.{0}} {η₀ : A₀ ⟶ B₀} {P₀ : B₀ _⦋0⦌ → Prop}
    (h : ∃ φ : A₀ ⟶ (fullOn B₀ P₀ : SSet.{0}), φ ≫ (fullOn B₀ P₀).ι = η₀ ∧ IsWeakEquivalence φ)
    {η : A ⟶ B} (α : SSet.uliftFunctor.{w, 0}.obj A₀ ≅ A) (β : SSet.uliftFunctor.{w, 0}.obj B₀ ≅ B)
    (w : α.hom ≫ η = SSet.uliftFunctor.{w, 0}.map η₀ ≫ β.hom)
    (hP : ∀ b, P (β.hom.app (op ⦋0⦌) b) ↔ P₀ b.down) :
    ∃ φ : A ⟶ (fullOn B P : SSet.{w}), φ ≫ (fullOn B P).ι = η ∧ IsWeakEquivalence φ := by
  obtain ⟨φ₀, hφ₀, hφ₀w⟩ := h
  let i := SSet.uliftFunctor.{w, 0}.map (fullOn B₀ P₀).ι ≫ β.hom
  let j := SSet.Subcomplex.lift i (range_le_fullOn (P := P) i fun a =>
    (hP _).2 (fullOn_ι_app (P := P₀) a.down))
  have hj : j ≫ (fullOn B P).ι = i := SSet.Subcomplex.lift_ι _ _
  have hβ : ∀ m, Function.Bijective (β.hom.app m) := fun m =>
    (isIso_iff_bijective _).1 inferInstance
  have : IsIso j := by
    have : ∀ m, IsIso (j.app m) := fun m => by
      refine (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun b => ?_⟩
      · have h := (hβ m).1 (congrArg Subtype.val hab :)
        exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))
      · obtain ⟨a, ha⟩ := (hβ m).2 b.1
        refine ⟨⟨a.down, fun v => (hP ((SSet.uliftFunctor.{w, 0}.obj B₀).map v.op a)).1 ?_⟩,
          Subtype.ext ha⟩
        rw [NatTrans.naturality_apply β.hom, ha]
        exact b.2 v
    exact NatIso.isIso_of_isIso_app _
  refine ⟨α.inv ≫ SSet.uliftFunctor.{w, 0}.map φ₀ ≫ j, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hj, ← Category.assoc (SSet.uliftFunctor.map _),
      ← Functor.map_comp, hφ₀, ← w, Iso.inv_hom_id_assoc]
  · exact (isWeakEquivalence_of_isIso _).comp
      ((CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hφ₀w).comp
        (isWeakEquivalence_of_isIso _))

end FullOn

variable {n : ℕ}

/-- **Retracting pieces**: above a small subdiagram of a symmetric monoidal complete target lies one
onto which countable diagrams retract and which is, up to isomorphism, the lift of a small symmetric
monoidal complete target. -/
theorem exists_retracting_piece {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (hC : IsSymmetricMonoidalComplete C) (T : SubDiagram (Functor.uncurry.obj C)) (hT : T.IsSmall) :
    ∃ (Y : SubDiagram (Functor.uncurry.obj C)) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (_ : liftGamma.{w} Z ≅ Y.curried),
      T ≤ Y ∧ RetractsCountable Y ∧ IsSymmetricMonoidalComplete Z := by
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma T hT
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried
    (hret.isSymmetricMonoidalComplete_curried hC)
  exact ⟨Y, Z, e, hTY, hret, hZ⟩

variable {F G : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}

/-- Maps from small simplicial sets to a value come from the lift of a small target above some small
subdiagram. -/
theorem HasSmallSupport.exists_lift_support (hF : HasSmallSupport F)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {K : SSet.{w}} (hK : ∀ m, Small.{0} (K.obj m))
    (s : K ⟶ F.obj C) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∀ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{w} Z ≅ Y.curried),
        ∃ s' : K ⟶ F.obj (liftGamma.{w} Z), s' ≫ F.map (e.hom ≫ Y.curriedIncl) = s := by
  obtain ⟨T, hT, h⟩ := hF.exists_support C K hK s
  refine ⟨T, hT, fun Y hY Z e => ?_⟩
  obtain ⟨s', hs'⟩ := h Y hY
  exact ⟨s' ≫ F.map e.inv, by
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, hs']⟩

/-- **Parts decided on small targets**: a natural map between constructions with small support is a
weak equivalence onto the vertices with a property at a symmetric monoidal complete target of any
universe when, at the lift of every small such target, it is one onto the vertices with a property
which only depends on the path component, maps to the large target keep the property, and a vertex
with the property at the large target has it in all retracting pieces above some small
subdiagram. -/
theorem HasSmallSupport.exists_equivalence_fullOn (hF : HasSmallSupport F) (hG : HasSmallSupport G)
    (η : F ⟶ G) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (P : (G.obj C) _⦋0⦌ → Prop)
    (PZ : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (G.obj (liftGamma.{w} Z)) _⦋0⦌ → Prop)
    (hinv : ∀ Z hZ x y, SSet.π₀.mk x = SSet.π₀.mk y → (PZ Z hZ x ↔ PZ Z hZ y))
    (hsmall : ∀ Z hZ, SSet.KanComplex (F.obj (liftGamma.{w} Z)) ∧
      SSet.KanComplex (G.obj (liftGamma.{w} Z)) ∧
      ∃ φ : F.obj (liftGamma.{w} Z) ⟶ (fullOn _ (PZ Z hZ) : SSet.{w}),
        φ ≫ (fullOn _ (PZ Z hZ)).ι = η.app (liftGamma.{w} Z) ∧ IsWeakEquivalence φ)
    (hmap : ∀ Z hZ (g : liftGamma.{w} Z ⟶ C) z, PZ Z hZ z → P ((G.map g).app (op ⦋0⦌) z))
    (hpieces : ∀ x, P x → ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧
      ∀ Y, T ≤ Y → RetractsCountable Y → ∀ Z hZ (e : liftGamma.{w} Z ≅ Y.curried) z,
        (G.map (e.hom ≫ Y.curriedIncl)).app (op ⦋0⦌) z = x → PZ Z hZ z) :
    ∃ φ : F.obj C ⟶ (fullOn (G.obj C) P : SSet.{w}),
      φ ≫ (fullOn (G.obj C) P).ι = η.app C ∧ IsWeakEquivalence φ := by
  have hΔ (l : ℕ) : ∀ m, Small.{0} ((Δ[l] : SSet.{w}).obj m) :=
    CobordismGeneral.Localisation.small_stdSimplex_obj ⦋l⦌
  have := hF.kanComplex_obj hC fun Z hZ _ => (hsmall Z hZ).1
  have := hG.kanComplex_obj hC fun Z hZ _ => (hsmall Z hZ).2.1
  -- the property only depends on the path component
  have hP : ∀ x y : (G.obj C) _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk y → P x → P y := fun x y h hx => by
    obtain ⟨a⟩ := nonempty_edge_of_π₀_mk_eq _ h
    obtain ⟨T₁, hT₁, h₁⟩ := hpieces x hx
    obtain ⟨T₂, hT₂, h₂⟩ := hG.exists_lift_support (hΔ 1) (SSet.yonedaEquiv.symm a.edge)
    obtain ⟨Y, Z, e, hle, hr, hZ⟩ := exists_retracting_piece hC (T₁ ⊔ T₂) (hT₁.sup hT₂)
    obtain ⟨s, hs⟩ := h₂ Y (le_sup_right.trans hle) Z e
    let b := SSet.yonedaEquiv s
    have hb : ((G.map (e.hom ≫ Y.curriedIncl)).app (op ⦋1⦌)) b = a.edge :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hs).trans
        (Equiv.apply_symm_apply _ _))
    have hδ (i : Fin 2) : (G.map (e.hom ≫ Y.curriedIncl)).app (op ⦋0⦌)
        ((G.obj (liftGamma.{w} Z)).δ i b) = (G.obj C).δ i a.edge := by
      rw [← hb]
      exact NatTrans.naturality_apply (G.map (e.hom ≫ Y.curriedIncl)) _ b
    have hx' := h₁ Y (le_sup_left.trans hle) hr Z hZ e _ ((hδ 1).trans a.src_eq)
    have hy' := (hinv Z hZ _ _ (SSet.π₀.sound (SSet.Edge.mk' b))).1 hx'
    exact ((hδ 0).trans a.tgt_eq) ▸ hmap Z hZ (e.hom ≫ Y.curriedIncl) _ hy'
  have := kanComplex_fullOn (P := P) fun x y h => ⟨hP x y h, hP y x h.symm⟩
  -- the values of the map have the property
  have hval : ∀ z, P ((η.app C).app (op ⦋0⦌) z) := fun z => by
    obtain ⟨T, hT, h⟩ := hF.exists_lift_support (hΔ 0) (SSet.yonedaEquiv.symm z)
    obtain ⟨Y, Z, e, hle, -, hZ⟩ := exists_retracting_piece hC T hT
    obtain ⟨s, hs⟩ := h Y hle Z e
    obtain ⟨-, -, φ, hφ, -⟩ := hsmall Z hZ
    have hz : (F.map (e.hom ≫ Y.curriedIncl)).app (op ⦋0⦌) (SSet.yonedaEquiv s) = z :=
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hs).trans
        (Equiv.apply_symm_apply _ _))
    have h₁ := hmap Z hZ (e.hom ≫ Y.curriedIncl) _
      (fullOn_ι_app (φ.app (op ⦋0⦌) (SSet.yonedaEquiv s)))
    have h₂ : (G.map (e.hom ≫ Y.curriedIncl)).app (op ⦋0⦌)
        ((fullOn _ (PZ Z hZ)).ι.app (op ⦋0⦌) (φ.app (op ⦋0⦌) (SSet.yonedaEquiv s))) =
        (η.app C).app (op ⦋0⦌) z := by
      rw [← hz]
      have h := (congrArg (· ≫ G.map (e.hom ≫ Y.curriedIncl)) hφ).trans
        (η.naturality (e.hom ≫ Y.curriedIncl)).symm
      exact congrArg (fun g : F.obj (liftGamma.{w} Z) ⟶ G.obj C =>
        g.app (op ⦋0⦌) (SSet.yonedaEquiv s)) h
    exact h₂ ▸ h₁
  let φC := SSet.Subcomplex.lift (η.app C) (range_le_fullOn (P := P) (η.app C) hval)
  have hφC : φC ≫ (fullOn (G.obj C) P).ι = η.app C := SSet.Subcomplex.lift_ι _ _
  refine ⟨φC, hφC, isWeakEquivalence_of_factors φC fun l σ τ hστ => ?_⟩
  obtain ⟨T₁, hT₁, h₁⟩ := hF.exists_lift_support
    (fun m => have := hΔ l m; (inferInstance : Small.{0} ((∂Δ[l] : SSet.{w}).obj m))) σ
  obtain ⟨T₂, hT₂, h₂⟩ := hG.exists_lift_support (hΔ l) (τ ≫ (fullOn _ P).ι)
  choose S hS hS' using fun v : (Δ[l] : SSet.{w}) _⦋0⦌ =>
    hpieces _ (fullOn_ι_app (τ.app (op ⦋0⦌) v))
  have := hΔ l (op ⦋0⦌)
  obtain ⟨Y, Z, e, hle, hr, hZ⟩ := exists_retracting_piece hC (T₁ ⊔ T₂ ⊔ ⨆ v, S v)
    ((hT₁.sup hT₂).sup (isSmall_iSup hS))
  obtain ⟨σ', hσ'⟩ := h₁ Y ((le_sup_left.trans le_sup_left).trans hle) Z e
  obtain ⟨τ₁, hτ₁⟩ := h₂ Y ((le_sup_right.trans le_sup_left).trans hle) Z e
  let g := e.hom ≫ Y.curriedIncl
  have hτP : ∀ v, PZ Z hZ (τ₁.app (op ⦋0⦌) v) := fun v =>
    hS' v Y (((le_iSup S v).trans le_sup_right).trans hle) hr Z hZ e _
      (congrArg (fun t : Δ[l] ⟶ G.obj C => t.app (op ⦋0⦌) v) hτ₁)
  let τ' := SSet.Subcomplex.lift τ₁ (range_le_fullOn (P := PZ Z hZ) τ₁ hτP)
  have hτ' : τ' ≫ (fullOn _ (PZ Z hZ)).ι = τ₁ := SSet.Subcomplex.lift_ι _ _
  obtain ⟨hK, hK', φ, hφ, hφw⟩ := hsmall Z hZ
  have hq := fullOnMap_ι (G.map g) (hmap Z hZ g)
  have : Mono (G.map g) := by
    have := hG.mono C Y
    rw [Functor.map_comp]
    infer_instance
  refine ⟨F.obj (liftGamma.{w} Z), _, hK, kanComplex_fullOn (hinv Z hZ), φ, F.map g,
    fullOnMap (G.map g) (hmap Z hZ g), hφw, ?_, σ', τ', hσ', ?_, ?_⟩
  · rw [← cancel_mono (fullOn _ P).ι, Category.assoc, Category.assoc, hφC, hq, ← Category.assoc, hφ,
      η.naturality]
  · rw [← cancel_mono (fullOn _ P).ι, Category.assoc, hq, ← Category.assoc, hτ', hτ₁]
  · rw [← cancel_mono (fullOn _ (PZ Z hZ)).ι, Category.assoc, Category.assoc, hφ, hτ',
      ← cancel_mono (G.map g), Category.assoc, Category.assoc, ← η.naturality, hτ₁,
      ← Category.assoc, hσ', ← hφC, ← Category.assoc, hστ, Category.assoc]

end StandardForms.AnySize
