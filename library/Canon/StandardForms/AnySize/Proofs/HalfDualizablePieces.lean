import Canon.StandardForms.AnySize.HalfDualizable
import Canon.StandardForms.AnySize.Proofs.DualizablePieces
import Canon.StandardForms.AnySize.Proofs.RelatedEvaluation
import Canon.StandardForms.AnySize.Proofs.RightAdjointPieces

/-!
# Half dualizable objects in the retracting pieces of a large target

A half dualizable object of a symmetric monoidal complete 2-fold Segal space of any universe is half
dualizable in all pieces above some small one onto which countable diagrams retract.

## Main results

* `StandardForms.AnySize.IsHalfDualizable.exists_piece`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie.AnyUniverse
open CobordismLow.DualLink (zeroSliceFunctor hoArrow exists_hoArrow_eq isIso_hoArrow_iff
  hoArrow_map hoArrow_injective isSegalSpace_zeroSlice bijective_objZero
  zeroSliceFunctor_map_objZero)
open CobordismProgram (isSymmetricMonoidal_truncationOne)
open HigherCat.NUpleSimplicialSpace (truncation objMap)

noncomputable section

namespace StandardForms.AnySize

section Demand

variable {D : Type} [SmallCategory D]

/-- An element of a value of a construction with countable support comes from every subdiagram
above some small one. -/
theorem _root_.CobordismLurie.AnyUniverse.IsCountablySupported.exists_small_support
    {F : (D ⥤ SSet.{w}) ⥤ Type w} (hF : IsCountablySupported F) {X : D ⥤ SSet.{w}} (a : F.obj X) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y → ∃ b : F.obj Y.diagram, F.map Y.incl b = a := by
  obtain ⟨W, f, b, hW, rfl⟩ := hF.exists_preimage X a
  refine ⟨SubDiagram.range f, isSmall_range f fun K m => have := hW K m; inferInstance,
    fun Y hY => ⟨F.map (SubDiagram.toRange f ≫ SubDiagram.mapLe hY) b, ?_⟩⟩
  rw [← Functor.map_comp_apply, Category.assoc, SubDiagram.mapLe_incl, SubDiagram.toRange_incl]

/-- The inclusion of a retracting subdiagram is injective on the values of a construction with
countable support. -/
theorem _root_.CobordismLurie.AnyUniverse.IsCountablySupported.injective_incl
    {F : (D ⥤ SSet.{w}) ⥤ Type w} (hF : IsCountablySupported F) {X : D ⥤ SSet.{w}}
    {Y : SubDiagram X} (hY : RetractsCountable Y) : Function.Injective (F.map Y.incl) :=
  fun a b => (IsSupportedPred.eq (F := FunctorToTypes.prod F F) hF (fun _ p => p.1) (fun _ p => p.2)
    (fun _ _ => rfl) fun _ _ => rfl).of_incl (hF.prod hF) hY (a, b)

/-- **Isomorphisms on demand**: an isomorphism of the homotopy category comes from every retracting
piece above some small one. -/
theorem exists_piece_iso {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 1}
    (hΦ : HasSupportedLevels Φ) {X : D ⥤ SSet.{w}} (sX : IsSegalSpace (Φ.obj X).zeroSlice)
    {x y : hoCat (Φ.obj X)} (S : x ≅ y) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y → RetractsCountable Y →
      IsSegalSpace (Φ.obj Y.diagram).zeroSlice → ∀ (a b : hoCat (Φ.obj Y.diagram))
        (ha : (hoCat.map (Φ.map Y.incl)).obj a = x) (hb : (hoCat.map (Φ.map Y.incl)).obj b = y),
        ∃ S' : a ≅ b, (hoCat.map (Φ.map Y.incl)).map S'.hom =
          eqToHom ha ≫ S.hom ≫ eqToHom hb.symm := by
  let L := Φ ⋙ zeroSliceFunctor
  have hL : ∀ n, IsCountablySupportedSpace (levelAt L n) := fun n =>
    hΦ (op ((consFunctor 0).obj (n.unop, zeroIndex 0)))
  obtain ⟨T, hT, h⟩ := (isCountablySupported_hoArrows hL).exists_small_support (hoArrow sX S.hom)
  refine ⟨T, hT, fun Y hle hY sY a b ha hb => ?_⟩
  obtain ⟨u, hu⟩ := h Y hle
  subst ha hb
  have hi := (hL (op ⦋0⦌) (op ⦋0⦌)).injective_incl hY
  obtain ⟨f, rfl⟩ := exists_hoArrow_eq sY (p := a) (q := b) u
    (hi ((congrArg HoArrow.src hu).trans (zeroSliceFunctor_map_objZero _ a.as).symm))
    (hi ((congrArg HoArrow.tgt hu).trans (zeroSliceFunctor_map_objZero _ b.as).symm))
  have := (isIso_hoArrow_iff sY f).1 ((isSupportedPred_isIso hL).of_incl
    (isCountablySupported_hoArrows hL) hY (hoArrow sY f)
      (hu ▸ (isIso_hoArrow_iff sX S.hom).2 inferInstance))
  refine ⟨asIso f, hoArrow_injective sX ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hoArrow_map sY sX _ f).trans hu

end Demand

/-- A twisted coevaluation that is related to an evaluation stays so at an equal object. -/
theorem exists_twist_of_eq {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    {R : ∀ {a b : D}, (a ⟶ b) → (b ⟶ a) → Prop} {x x' y : D} (e : x' = x) (p : ExactPairing x y)
    {S : x ⟶ x} (h : R ((β_ x y).hom ≫ p.evaluation') (p.coevaluation' ≫ S ▷ y)) :
    ∃ p' : ExactPairing x' y, R ((β_ x' y).hom ≫ p'.evaluation')
      (p'.coevaluation' ≫ (eqToHom e ≫ S ≫ eqToHom e.symm) ▷ y) := by
  subst e
  exact ⟨p, by simpa using h⟩

/-- **Half dualizable objects descend**: a half dualizable object is half dualizable in all
retracting pieces above some small one. -/
theorem IsHalfDualizable.exists_piece {X : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    {hX : IsSymmetricMonoidalComplete (Functor.curry.obj X)}
    {x : ((valueAt (1 : ℕ)).obj X).Obj} (hx : IsHalfDualizable hX x) :
    ∃ T : SubDiagram X, T.IsSmall ∧ ∀ Y, T ≤ Y → RetractsCountable Y →
      ∀ (hY : IsSymmetricMonoidalComplete (Functor.curry.obj Y.diagram))
        (z : ((valueAt (1 : ℕ)).obj Y.diagram).Obj),
        objMap ((valueAt (1 : ℕ)).map Y.incl) z = x → IsHalfDualizable hY z := by
  have hA : IsSymmetricMonoidal (lowPart.obj X) := isSymmetricMonoidal_truncationOne hX.1
  obtain ⟨y, p, S, hS⟩ := hx
  have sX := isSegalSpace_zeroSlice hA (1 : ℕ)
  obtain ⟨T, hT, h⟩ := exists_piece_iso (Φ := valueAt (1 : ℕ) ⋙ truncation 1 1)
    (fun K => hasSupportedLevels_valueAt (1 : ℕ) ((appendZeroFunctor 1 1).op.obj K)) sX S
  refine ⟨T, hT, fun Y hle hr hY z hz => ?_⟩
  have hA' : IsSymmetricMonoidal (lowPart.obj Y.diagram) := isSymmetricMonoidal_truncationOne hY.1
  have sY := isSegalSpace_zeroSlice hA' (1 : ℕ)
  let D := hoCat ((truncation 1 1).obj ((valueAt (1 : ℕ)).obj X))
  let D' := hoCat ((truncation 1 1).obj ((valueAt (1 : ℕ)).obj Y.diagram))
  let z' : D' := hoCat.mk (toTruncObj z)
  let F : D' ⥤ D := hoCat.map ((truncation 1 1).map ((valueAt (1 : ℕ)).map Y.incl))
  have e : F.obj z' = hoCat.mk (toTruncObj x) := by
    rw [← hz]
    exact congrArg hoCat.mk (congrArg (fun t => t.app (op ⦋0⦌) z) (((valueAt (1 : ℕ)).map
      Y.incl).naturality (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op))
  obtain ⟨S', hS'⟩ := h Y hle hr sY z' z' e e
  let _ : MonoidalCategory D := (hoSymmMonoidal hA).1
  let _ : SymmetricCategory D := (hoSymmMonoidal hA).2
  let _ : MonoidalCategory D' := (hoSymmMonoidal hA').1
  let _ : SymmetricCategory D' := (hoSymmMonoidal hA').2
  obtain ⟨p', h'⟩ := exists_twist_of_eq
    (R := fun f g => IsRightAdjointHom ((valueAt (1 : ℕ)).obj X) f g) e p hS
  obtain ⟨d⟩ : CobordismLow.IsDualizable hA' (toTruncObj z) :=
    isDualizable_of_incl hr hA hA' (z := toTruncObj z)
      ⟨@HasRightDual.mk D _ (hoSymmMonoidal hA).1 _ y p'⟩
  obtain ⟨b⟩ : Nonempty F.Braided := @InducedComparisons.nonempty_braided_map
    (lowPart.obj Y.diagram) (lowPart.obj X) (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2
    (hoSymmMonoidal_nonempty_comparisons hA') hA' (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) (lowPart.map Y.incl)
  rw [← hS'] at h'
  exact ⟨_, d.exact, S', .of_incl (hasSupportedLevels_valueAt (1 : ℕ)) hr
    (fun M => (hX.2 _).2.1 _) sX sY (related_map_evaluation
      (R := fun f g => IsRightAdjointHom ((valueAt (1 : ℕ)).obj X) f g)
      (isRightAdjointHom_conj_iso_of_complete hX) F _ p' h')⟩

end StandardForms.AnySize
