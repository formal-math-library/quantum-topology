import Canon.Topology.Category.DeltaGenerated.Quillen.Header
import Canon.Topology.Category.DeltaGenerated.Quillen.PiW
import Canon.Topology.Category.DeltaGenerated.Quillen.Deform

universe u

open CategoryTheory HomotopicalAlgebra Topology unitInterval MorphismProperty

namespace DeltaGeneratedQuillen

open DeltaGenerated

variable {A B : DeltaGenerated.{u}}

/-- The space of pairs `(a, γ)` with `γ` a path in `B` ending at `f a`, Delta-generated. -/
noncomputable abbrev endPathsObj (f : A ⟶ B) : DeltaGenerated.{u} :=
  TopCat.toDeltaGenerated.obj (TopCat.of (EndPaths f.hom.hom))

/-- The start map `(a, γ) ↦ γ 0` of `endPathsObj f`. -/
noncomputable def endPathsStartHom (f : A ⟶ B) : endPathsObj f ⟶ B :=
  ObjectProperty.homMk (TopCat.ofHom ((endPathsStart f.hom.hom).comp
    ⟨_, WithGeneratedByTopology.continuous_equiv (X := fun n ↦ Fin n → ℝ)⟩))

/-- The constant paths at the image of `f`: `a ↦ (a, const (f a))`. -/
noncomputable def endPathsConst (f : A ⟶ B) : A ⟶ endPathsObj f :=
  ObjectProperty.homMk (TopCat.ofHom
    ⟨fun a => WithGeneratedByTopology.equiv.symm
      (⟨(a, ContinuousMap.const I (f.hom.hom a)), rfl⟩ : EndPaths f.hom.hom),
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n ↦ Fin n → ℝ) _).mpr
      (Continuous.subtype_mk (continuous_id.prodMk
        (ContinuousMap.continuous_const'.comp f.hom.hom.continuous)) _)⟩)

/-- The start map of `endPathsObj f` is a Serre fibration, hence `J`-injective. -/
theorem jgen_rlp_endPathsStartHom (f : A ⟶ B) : Jgen.{u}.rlp (endPathsStartHom f) :=
  jgen_rlp_of_isSerreFibration _
    (isSerreFibration_equiv _ (isSerreFibration_endPathsStart f.hom.hom))

/-- The square `(endPathsConst f, 𝟙 B)` from `f` to the start map commutes. -/
theorem commSq_endPaths (f : A ⟶ B) :
    CommSq (endPathsConst f) f (endPathsStartHom f) (𝟙 B) :=
  ⟨ObjectProperty.hom_ext _ (TopCat.ext fun _ => rfl)⟩

/-- H4, proved: every map with the left lifting property against the `J`-injectives is a weak
homotopy equivalence. -/
theorem h4 : H4_Jcof_weq.{u} := by
  intro A B f hf
  obtain ⟨l⟩ := ((hf _ (jgen_rlp_endPathsStartHom f)).sq_hasLift
    (commSq_endPaths f)).exists_lift
  let L : C(B, EndPaths f.hom.hom) :=
    ⟨fun b => WithGeneratedByTopology.equiv (l.l.hom.hom b),
      WithGeneratedByTopology.continuous_equiv.comp l.l.hom.hom.continuous⟩
  let r : C(B, A) := ⟨fun b => (L b).1.1,
    continuous_fst.comp (continuous_subtype_val.comp L.continuous)⟩
  let γ : C(B, C(I, B)) := ⟨fun b => (L b).1.2,
    continuous_snd.comp (continuous_subtype_val.comp L.continuous)⟩
  have hL : ∀ a, L (f.hom.hom a) = ⟨(a, ContinuousMap.const I (f.hom.hom a)), rfl⟩ :=
    fun a => congrArg (fun φ : A ⟶ endPathsObj f => φ.hom.hom a) l.fac_left
  have h0 : ∀ b, γ.uncurry (b, 0) = b :=
    fun b => congrArg (fun φ : B ⟶ B => φ.hom.hom b) l.fac_right
  refine (weakHomotopyEquivalences_iff f).mpr
    (bijective_of_deformation f.hom.hom r (fun a => ?_) γ.uncurry h0 (fun b => (L b).2)
      (fun a t => ?_))
  · change (L (f.hom.hom a)).1.1 = a
    rw [hL]
  · change (L (f.hom.hom a)).1.2 t = f.hom.hom a
    rw [hL]
    rfl

end DeltaGeneratedQuillen
