import Canon.Lemmas.ComplementaryLemmas.KlrDual.Biduality
import Canon.Models.KlrOneStrand
import Canon.RepresentationTheory.Categorification.KLR.ProjectiveDual

/-!
# Tests for the duality of graded projective modules over `R(ν)`
-/

namespace ComplementaryLemmas.KlrDual

noncomputable section

open CategoryTheory Opposite QuiverHecke SimpleGraph IdemModule

universe uI uk

variable {I : Type uI} {G : SimpleGraph I} {k : Type uk} [CommRing k] {ν : I →₀ ℕ}
  (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi k ψ)

/-- An isomorphism of the underlying graded modules is an isomorphism in `R(ν)-pmod`. -/
def pmodIso {P Q : G.KlrPMod.{max uI uk} k ν}
    (e : toGraded.obj P.obj.obj ≅ toGraded.obj Q.obj.obj) : P ≅ Q where
  hom := ObjectProperty.homMk (ObjectProperty.homMk ⟨e.hom.1, e.hom.2⟩)
  inv := ObjectProperty.homMk (ObjectProperty.homMk ⟨e.inv.1, e.inv.2⟩)
  hom_inv_id := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (GradedKlrModule.Hom.ext (congrArg Subtype.val e.hom_inv_id)))
  inv_hom_id := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (GradedKlrModule.Hom.ext (congrArg Subtype.val e.inv_hom_id)))

/-- An element of the dual of `P` is a linear map `P → R(ν)`, and every linear map occurs. -/
def projDualEquiv (P : G.KlrPMod.{max uI uk} k ν) :
    ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op P)).obj.obj.carrier
      ≃ₗ[G.KlrHull k ν.degree] P.obj.obj.projDualPinned ψ hψ :=
  LinearEquiv.ofBijective (M₂ := P.obj.obj.projDualPinned ψ hψ)
    { toFun := fun f => GradedModuleCatB.dualVal ψ (unop_mem hψ) (P := toGraded.obj P.obj.obj) f
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => LinearMap.ext fun p =>
        GradedModuleCatB.dualVal_smul_apply ψ (unop_mem hψ) (P := toGraded.obj P.obj.obj) a f p }
    ⟨GradedModuleCatB.dualVal_injective ψ (unop_mem hψ), fun f =>
      have : Module.Finite (G.KlrHull k ν.degree) (toGraded.obj P.obj.obj) := P.obj.property
      ⟨GradedModuleCatB.dualMk ψ (unop_mem hψ) (P := toGraded.obj P.obj.obj) f
        (GradedModuleCatB.mem_iSup_homDeg_of_finite (toGraded.obj P.obj.obj)
          (show P.obj.obj.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from f)), rfl⟩⟩

/-- The part of degree `d` of the dual consists of the linear maps that raise degrees by `d`. -/
theorem mem_grading_iff (P : G.KlrPMod.{max uI uk} k ν) (d : ℤ)
    (f : ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op P)).obj.obj.carrier) :
    f ∈ ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op P)).obj.obj.grading d ↔
      (show P.obj.obj.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
        projDualEquiv ψ hψ P f) ∈ P.obj.obj.projDualGradedPart d :=
  Iff.rfl

/-- The functor sends a map `g : P → Q` to the composition of linear maps `Q → R(ν)` with `g`. -/
theorem map_apply {P Q : G.KlrPMod.{max uI uk} k ν} (g : P ⟶ Q)
    (f : ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op Q)).obj.obj.carrier)
    (p : P.obj.obj.carrier) :
    (show P.obj.obj.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
        projDualEquiv ψ hψ P (((GradedKlrModule.projDualFunctorPinned ψ hψ).map g.op).hom.hom.hom f))
          p =
      (show Q.obj.obj.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
        projDualEquiv ψ hψ Q f) (g.hom.hom.hom p) :=
  rfl

/-- The duality reverses grading shifts: the dual of `P{a}` is the dual of `P` shifted
by `-a`. -/
theorem nonempty_dual_shift_iso (P : G.KlrPMod.{max uI uk} k ν) (a : ℤ) :
    Nonempty ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op (KlrPMod.shift G k ν a P)) ≅
      KlrPMod.shift G k ν (-a) ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op P))) := by
  obtain ⟨e⟩ := GradedModuleCatB.nonempty_dual_shift_iso ψ (unop_mem hψ) (toGraded.obj P.obj.obj) a
  exact ⟨pmodIso e⟩

/-- The map from `P` to its double dual, `p ↦ (f ↦ ψ(f(p)))`, is an isomorphism, natural in
`P`. -/
def bidualIso :
    𝟭 (G.KlrPMod.{max uI uk} k ν) ≅ (GradedKlrModule.projDualFunctorPinned ψ hψ).rightOp ⋙
      GradedKlrModule.projDualFunctorPinned ψ hψ :=
  NatIso.ofComponents
    (fun P => pmodIso (GradedDual.bidualIso ψ (unop_mem hψ) (unop_unop hψ)
      (isFGProjective_toGraded P)))
    fun g => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext
      (congrArg Subtype.val (GradedDual.toBidual_naturality ψ (unop_mem hψ) (unop_unop hψ)
        (toGraded.map g.hom.hom)))))

/-- The duality is a contravariant self-equivalence of `R(ν)-pmod`, and its own inverse. -/
def projDualEquivalence : (G.KlrPMod.{max uI uk} k ν)ᵒᵖ ≌ G.KlrPMod.{max uI uk} k ν :=
  CategoryTheory.Equivalence.mk (GradedKlrModule.projDualFunctorPinned ψ hψ)
    (GradedKlrModule.projDualFunctorPinned ψ hψ).rightOp
    (NatIso.ofComponents (fun P => ((bidualIso ψ hψ).app P.unop).symm.op)
      fun g => Quiver.Hom.unop_inj ((bidualIso ψ hψ).inv.naturality g.unop).symm)
    (bidualIso ψ hψ).symm

/-- The duality is a contravariant self-equivalence of `R(ν)-pmod`. -/
theorem isEquivalence_projDualFunctorPinned :
    (GradedKlrModule.projDualFunctorPinned ψ hψ).IsEquivalence :=
  (projDualEquivalence ψ hψ).isEquivalence_functor

/-- Modules with isomorphic duals are isomorphic. -/
theorem nonempty_iso_of_dual {P Q : G.KlrPMod.{max uI uk} k ν}
    (h : Nonempty ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op P) ≅
      (GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op Q))) : Nonempty (P ≅ Q) := by
  obtain ⟨e⟩ := h
  exact ⟨((projDualEquivalence ψ hψ).functor.preimageIso e).unop.symm⟩

section Sequence

variable (k) (i : Fin ν.degree → I)

theorem idem_mul_self :
    (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) * Hull.gen _ _ ∅ (.idem i) =
      Hull.gen _ _ ∅ (.idem i) := by
  classical
  rw [Hull.gen_idem_mul_gen_idem, if_pos rfl]

variable (G) in
/-- The graded module `R(ν) 1_i {a}` of a sequence `i`. -/
def seqGraded (a : ℤ) : GradedModuleCatB (G.klrGradedPart k ν.degree) :=
  (Datum.single (𝒜 := G.klrGradedPart k ν.degree) (Hull.gen _ _ ∅ (.idem i)) (idem_mul_self k i)
    (gen_mem_klrGradedPart (.idem i)) a).module

variable {i}

variable (G) in
/-- The module `P_i{a} = R(ν) 1_i {a}` of a sequence `i` of weight `ν`, in `R(ν)-pmod`. -/
def seqModule (hi : i ∈ KLR.seq ν.degree ν) (a : ℤ) : G.KlrPMod.{max uI uk} k ν :=
  have h (x : seqGraded G k i a) : G.klrUnit k ν • x = x := by
    classical
    let y : carrier (Matrix.of fun _ _ : Unit =>
      (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree)) := x
    have hy : y.1 () * Hull.gen _ _ ∅ (.idem i) = y.1 () := by
      have h := congrFun (mem_carrier.1 y.2) ()
      simpa [Matrix.vecMul, dotProduct] using h
    refine Subtype.ext (funext fun _ => ?_)
    change G.klrUnit k ν * y.1 () = y.1 ()
    rw [(klrUnit_commute G k ν _).eq, ← hy, mul_assoc, gen_idem_mul_klrUnit, if_pos hi]
  ⟨⟨ofGraded (seqGraded G k i a) h, (Datum.isFGProjective_module _).1⟩,
    projective_of_isFGProjective _ (Datum.isFGProjective_module _)⟩

/-- The dual of `P_i{a}` is `P_i{-a}`. -/
theorem nonempty_dual_seqModule_iso (hi : i ∈ KLR.seq ν.degree ν) (a : ℤ) :
    Nonempty ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj (op (seqModule G k hi a)) ≅
      seqModule G k hi (-a)) := by
  obtain ⟨e⟩ := GradedModuleCatB.nonempty_dual_single_iso ψ (unop_mem hψ)
    (AddMonoidHom.mk' (fun a => (ψ a).unop) fun a b => by rw [map_add, MulOpposite.unop_add])
    (fun a b => by rw [AddMonoidHom.mk'_apply, map_mul, MulOpposite.unop_mul])
    (unop_mem hψ) (fun _ => rfl) (unop_unop hψ) (Hull.gen _ _ ∅ (.idem i)) (idem_mul_self k i)
    (gen_mem_klrGradedPart (.idem i)) a
  have h : Datum.single (𝒜 := G.klrGradedPart k ν.degree) (ψ (Hull.gen _ _ ∅ (.idem i))).unop
      (by rw [hψ.2.1]; exact idem_mul_self k i)
      (unop_mem hψ 0 _ (gen_mem_klrGradedPart (.idem i))) (-a) =
      Datum.single (Hull.gen _ _ ∅ (.idem i)) (idem_mul_self k i)
        (gen_mem_klrGradedPart (.idem i)) (-a) :=
    Datum.ext' rfl (Matrix.ext fun _ _ => congrArg MulOpposite.unop (hψ.2.1 i))
  exact ⟨pmodIso (e ≪≫ eqToIso (congrArg Datum.module h))⟩

end Sequence

section OneStrand

open KlrOneStrand

/-- On one strand no nonzero element has negative degree. -/
theorem eq_zero_of_mem_neg {d : ℤ} (hd : d < 0) {x : G₁.KlrHull ℚ ν₁.degree}
    (hx : x ∈ G₁.klrGradedPart ℚ ν₁.degree d) : x = 0 := by
  have h : {x : G₁.KlrHull ℚ ν₁.degree | ∃ l : List (Gen (Fin 1) ν₁.degree),
      (l.map G₁.klrDegree).sum = d ∧ x = (l.map (Hull.gen _ ν₁.degree ∅)).prod} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨l, hl, -⟩
    have h : 0 ≤ (l.map G₁.klrDegree).sum := List.sum_nonneg fun z hz => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
      cases g with
      | idem => exact le_rfl
      | dot => exact zero_le_two
      | cross c => exact (Fin.cast degree_sub_one c).elim0
    omega
  rw [klrGradedPart, h, Submodule.span_empty] at hx
  exact hx

/-- On one strand the modules `R(ν)` and `R(ν){1}` have duals that are not isomorphic. -/
theorem isEmpty_dual_iso_dual_shift
    (ψ : (⊥ : SimpleGraph (Fin 1)).KlrHull ℚ (Finsupp.single (0 : Fin 1) 1).degree →+*
      ((⊥ : SimpleGraph (Fin 1)).KlrHull ℚ (Finsupp.single (0 : Fin 1) 1).degree)ᵐᵒᵖ)
    (hψ : (⊥ : SimpleGraph (Fin 1)).IsKlrPsi ℚ ψ) :
    IsEmpty ((GradedKlrModule.projDualFunctorPinned ψ hψ).obj
        (op ⟨klrRegularMod ⊥ ℚ (Finsupp.single (0 : Fin 1) 1) 0, projective_klrRegularMod _ 0⟩) ≅
      (GradedKlrModule.projDualFunctorPinned ψ hψ).obj
        (op ⟨klrRegularMod ⊥ ℚ (Finsupp.single (0 : Fin 1) 1) 1,
          projective_klrRegularMod _ 1⟩)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := nonempty_iso_of_dual ψ hψ ⟨e⟩
  have h0 := f.hom.hom.hom.map_mem 0 _ (klrRegularGen_mem (G := G₁) (k := ℚ) (ν := ν₁) 0)
  have h1 : f.hom.hom.hom.hom (klrRegularGen G₁ ℚ ν₁) = 0 :=
    Subtype.ext (eq_zero_of_mem_neg (by norm_num) (regularIncl_mem h0))
  have h2 : f.inv.hom.hom.hom (f.hom.hom.hom.hom (klrRegularGen G₁ ℚ ν₁)) =
      klrRegularGen G₁ ℚ ν₁ :=
    congrArg (fun g => g.hom.hom.hom (klrRegularGen G₁ ℚ ν₁)) f.hom_inv_id
  rw [h1, map_zero] at h2
  have h3 := congrArg (fun x : G₁.klrRegular ℚ ν₁ => ev x.1) h2
  rw [show ev (klrRegularGen G₁ ℚ ν₁).1 = 1 from ev_klrUnit] at h3
  exact zero_ne_one ((map_zero ev).symm.trans h3)

end OneStrand

end

end ComplementaryLemmas.KlrDual
