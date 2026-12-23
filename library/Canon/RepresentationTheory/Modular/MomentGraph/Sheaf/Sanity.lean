import Canon.RepresentationTheory.Modular.MomentGraph.Sheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ZMod

namespace MomentGraphSheafSanity

open TensorProduct MomentGraph

/-- `S = Sym_ℚ(ℚ ⊗ ℤ)`. -/
abbrev Sq := SymmetricAlgebra ℚ (ℚ ⊗[ℤ] ℤ)

/-- The moment graph of `ℙ¹ = SL₂/B`: vertices `e < s` (the Weyl group of `SL₂` in Bruhat order),
one edge `e — s` labelled by the simple root `α = 1 ∈ ℤ` (the `T`-fixed points and `T`-stable
curve of `ℙ¹`). The standard model of [F], Definition 2.1. -/
def p1 : MomentGraph ℤ (Fin 2) Unit where
  order := inferInstance
  src _ := 0
  tgt _ := 1
  lt_tgt _ := by decide
  label _ := 1
  label_ne_zero _ := one_ne_zero

/-- Two edges `0 → 1`, `0 → 2` with labels `l 0`, `l 1`. -/
def cherry (l : Fin 2 → ℤ × ℤ) (hl : ∀ e, l e ≠ 0) : MomentGraph (ℤ × ℤ) (Fin 3) (Fin 2) where
  order := inferInstance
  src _ := 0
  tgt e := e.succ
  lt_tgt e := by fin_cases e <;> decide
  label := l
  label_ne_zero := hl

/-- Labels `(1,0)`, `(1,2)`: independent over `ℚ`, equal over `𝔽₂`. -/
def cherryA : MomentGraph (ℤ × ℤ) (Fin 3) (Fin 2) := cherry ![(1, 0), (1, 2)] (by decide)

/-- Labels `(1,0)`, `(2,0)`: proportional. -/
def cherryB : MomentGraph (ℤ × ℤ) (Fin 3) (Fin 2) := cherry ![(1, 0), (2, 0)] (by decide)

/-- The label of `p1` in `S`. -/
abbrev α1 : Sq := p1.labelSym ℚ ()

/-- The augmentation `S → ℚ`. -/
noncomputable def aug : Sq →ₐ[ℚ] ℚ := SymmetricAlgebra.lift 0

/-- Evaluation `S → ℚ` at `1 ⊗ 1 ↦ 1`. -/
noncomputable def ev1 : Sq →ₐ[ℚ] ℚ :=
  SymmetricAlgebra.lift (AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap

theorem aug_α1 : aug α1 = 0 := by simp [aug, α1, MomentGraph.labelSym]

theorem ev1_α1 : ev1 α1 = 1 := by simp [ev1, α1, MomentGraph.labelSym, p1]

theorem α1_not_dvd_one : ¬ α1 ∣ 1 := fun h => by simpa [aug_α1] using map_dvd aug h

theorem α1_ne_zero : α1 ≠ 0 := fun h => by simpa [h] using ev1_α1

/-- The tuple `(z_0, z_1)`. -/
def tup (a b : Sq) : ↥(Set.univ : Set (Fin 2)) → Sq := fun x => ![a, b] x.1

/-- The ideal `(α)`. -/
abbrev Iα : Ideal Sq := Ideal.span {α1}

/-- The sheaf on `p1` with stalks `S`, edge module `S/α`, `ρ_0` the quotient map, `ρ_1 = top`. -/
noncomputable def qSheaf (top : ModuleCat.of Sq Sq ⟶ ModuleCat.of Sq (Sq ⧸ Iα)) :
    p1.Sheaf.{0} ℚ where
  stalk _ := ModuleCat.of Sq Sq
  edgeModule _ := ModuleCat.of Sq (Sq ⧸ Iα)
  label_smul e m := by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  restr x _ _ := if x = 0 then ModuleCat.ofHom (Submodule.mkQ Iα) else top

/-- The structure sheaf of `p1`: stalks `S`, edge module `S/α`, both restrictions the quotient
map; its global sections are the structure algebra `Z(ℙ¹)` (the equivariant cohomology of `ℙ¹`).
The standard model of [F], Definition 2.4. -/
noncomputable abbrev strSheaf : p1.Sheaf.{0} ℚ := qSheaf (ModuleCat.ofHom (Submodule.mkQ Iα))

/-- The sheaf with `ρ_1 = 0`. -/
noncomputable abbrev skewSheaf : p1.Sheaf.{0} ℚ := qSheaf 0

theorem one_not_mem_Iα : (1 : Sq) ∉ Iα := fun h => α1_not_dvd_one (Ideal.mem_span_singleton.1 h)

/-- The grading of `S`, with `α` in degree two. -/
abbrev SqGrading : ℤ → Submodule ℚ Sq := SymmetricAlgebra.evenGrading ℚ (ℚ ⊗[ℤ] ℤ)

theorem α1_mem : α1 ∈ SqGrading 2 := by
  rw [SqGrading, SymmetricAlgebra.evenGrading, if_pos ⟨by norm_num, even_two⟩,
    show (2 : ℤ).toNat / 2 = 1 from rfl, pow_one]
  exact LinearMap.mem_range_self _ _

/-- The image in `S/α` of the homogeneous component of degree `n`. -/
def quotientPiece (n : ℤ) : AddSubgroup (Sq ⧸ Iα) :=
  (SqGrading n).toAddSubgroup.map (Submodule.mkQ Iα).toAddMonoidHom

/-- `S/α` is the direct sum of the images of the homogeneous components of `S`. -/
theorem isInternal_quotientPiece : DirectSum.IsInternal quotientPiece := by
  classical
  have hI : Iα.IsHomogeneous SqGrading := Ideal.homogeneous_span _ _ fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨2, α1_mem⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · choose a ha hx' using fun n => (x n).2
    have h0 : ∑ n ∈ x.support, a n ∈ Iα := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hx,
        DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      exact Finset.sum_congr rfl fun n _ => hx' n
    refine DFinsupp.ext fun n => Subtype.ext ?_
    by_contra hn
    have hn' : n ∈ x.support := DFinsupp.mem_support_iff.2 fun h => hn (by rw [h]; rfl)
    have h1 := hI n h0
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_eq_single n (fun m _ hm => DirectSum.decompose_of_mem_ne SqGrading (ha m) hm)
        (fun h => absurd hn' h), DirectSum.decompose_of_mem_same SqGrading (ha n)] at h1
    exact hn ((hx' n).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 h1))
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨∑ n ∈ (DirectSum.decompose SqGrading a).support,
      DirectSum.of (fun n => quotientPiece n) n
        ⟨_, AddSubgroup.mem_map_of_mem _ (DirectSum.decompose SqGrading a n).2⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, DirectSum.sum_support_decompose]
    rfl

/-- The structure sheaf of `p1` is graded, `1` having degree zero in each stalk and `α` degree
two. -/
noncomputable def strGrading : strSheaf.Grading where
  stalk _ n := (SqGrading n).toAddSubgroup
  edgeModule _ := quotientPiece
  isInternal_stalk _ := DirectSum.Decomposition.isInternal SqGrading
  isInternal_edgeModule _ := isInternal_quotientPiece
  gradedSMul_stalk _ := ⟨fun _ _ _ _ ha hm => SetLike.GradedMul.mul_mem ha hm⟩
  gradedSMul_edgeModule _ := ⟨by
    rintro i j a _ ha ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, rfl⟩⟩
  restr_mem {x e} h n m hm := by
    have : (strSheaf.restr x e h).hom = Submodule.mkQ Iα := by
      dsimp only [strSheaf, qSheaf]
      split_ifs <;> rfl
    rw [this]
    exact ⟨m, hm, rfl⟩

/-- In the shifted grading `M{2}` of the structure sheaf the section `1` has degree `-2`. -/
theorem one_mem_shift_strGrading : (1 : Sq) ∈ (strGrading.shift 2).stalk 0 (-2) := by
  change (1 : Sq) ∈ SqGrading (2 + -2)
  rw [add_neg_cancel]
  exact SetLike.GradedOne.one_mem

/-- A single vertex. -/
def point : MomentGraph ℤ Unit Empty where
  order := inferInstance
  src := Empty.elim
  tgt := Empty.elim
  lt_tgt e := e.elim
  label := Empty.elim
  label_ne_zero e := e.elim

/-- The sheaf on a point with the stalk `S/(y - 1)`, `y` a generator of `Y`. -/
noncomputable def evSheaf : point.Sheaf.{0} ℚ where
  stalk _ := (ModuleCat.restrictScalars ev1.toRingHom).obj (ModuleCat.of ℚ ℚ)
  edgeModule := Empty.elim
  label_smul e := e.elim
  restr _ e := e.elim

/-- Not every sheaf has a grading: `y` acts on the stalk `S/(y - 1)` as the identity, and not by a
map of degree two. -/
theorem isEmpty_grading_evSheaf : IsEmpty evSheaf.Grading := by
  refine ⟨fun γ => ?_⟩
  have hy (m : evSheaf.stalk ()) : α1 • m = m := by
    change ev1 α1 * (show ℚ from m) = m
    rw [ev1_α1, one_mul]
  have h0 (n : ℤ) : γ.stalk () n = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun m hm => ?_
    have h2 := (γ.gradedSMul_stalk ()).smul_mem α1_mem hm
    rw [hy] at h2
    exact ((γ.isInternal_stalk ()).addSubgroup_iSupIndep.pairwiseDisjoint
      (show n ≠ 2 + n by omega)).le_bot ⟨hm, h2⟩
  obtain ⟨x, hx⟩ := (γ.isInternal_stalk ()).2 (1 : ℚ)
  have hx0 : x = 0 := DFinsupp.ext fun n => Subtype.ext <|
    (AddSubgroup.eq_bot_iff_forall _).1 (h0 n) _ (x n).2
  rw [hx0, map_zero] at hx
  exact zero_ne_one (α := ℚ) hx

theorem tmul_mem_span {K : Type*} [Field K] {v w : ℤ × ℤ}
    (h : (1 : K) ⊗ₜ[ℤ] v ∈ K ∙ ((1 : K) ⊗ₜ[ℤ] w)) :
    ∃ c : K, (v.1 : K) = c * w.1 ∧ (v.2 : K) = c * w.2 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  refine ⟨c, ?_, ?_⟩
  · have := congrArg ((AlgebraTensorModule.rid ℤ K K).toLinearMap ∘ₗ
      (LinearMap.fst ℤ ℤ ℤ).baseChange K) hc
    simpa [eq_comm] using this
  · have := congrArg ((AlgebraTensorModule.rid ℤ K K).toLinearMap ∘ₗ
      (LinearMap.snd ℤ ℤ ℤ).baseChange K) hc
    simpa [eq_comm] using this

/-- A loop is not an edge of a moment graph: there is none on one vertex with one edge. -/
theorem no_momentGraph_with_loop (G : MomentGraph ℤ Unit Unit) : False :=
  @lt_irrefl Unit G.order.toPreorder () (G.lt_tgt ())

/-- The ends of an edge are comparable: no moment graph on `Fin 2` whose order is the discrete
order (`x ≤ y ↔ x = y`) has an edge. -/
theorem no_edge_of_discrete_order {E : Type*} (G : MomentGraph ℤ (Fin 2) E)
    (h : ∀ x y, G.order.le x y ↔ x = y) : IsEmpty E := by
  refine ⟨fun e => ?_⟩
  have := G.lt_tgt e
  rw [@lt_iff_le_not_ge _ G.order.toPreorder] at this
  change G.order.le _ _ ∧ ¬ G.order.le _ _ at this
  rw [h, h] at this
  exact this.2 this.1.symm

/-- Labels are nonzero, hence so are their images `1 ⊗ α(E)` in `S = Sym_ℚ(ℚ ⊗ ℤ)`. -/
theorem labelSym_ne_zero {V E : Type*} (G : MomentGraph ℤ V E) (e : E) :
    G.labelSym ℚ e ≠ 0 := fun h =>
  G.label_ne_zero e (by simpa [ev1, MomentGraph.labelSym] using congrArg ev1 h)

/-- `(1,0)`, `(1,2)` at a vertex: GKM over `ℚ`. -/
theorem gkm_cherryA_rat : cherryA.IsGKMPair ℚ Set.univ := by
  intro e e' x y y' _ _ _ hyy' he he' hmem
  obtain ⟨c, h1, h2⟩ := tmul_mem_span hmem
  fin_cases e <;> fin_cases e'
  · exact hyy' (Sym2.congr_right.1 (he.symm.trans he'))
  · norm_num [cherryA, cherry] at h1 h2
    linarith
  · norm_num [cherryA, cherry] at h1 h2
  · exact hyy' (Sym2.congr_right.1 (he.symm.trans he'))

/-- The same labels are not GKM over `𝔽₂`: the condition lives in `Y ⊗ K`, not in `Y`. -/
theorem not_gkm_cherryA_zmod2 : ¬ cherryA.IsGKMPair (ZMod 2) Set.univ := by
  intro h
  refine h 1 0 0 2 1 trivial trivial trivial (by decide) (by decide) (by decide) ?_
  show (1 : ZMod 2) ⊗ₜ[ℤ] ((1, 2) : ℤ × ℤ) ∈ ZMod 2 ∙ ((1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ))
  have e : ((1, 2) : ℤ × ℤ) = (1, 0) + (2 : ℤ) • (0, 1) := by decide
  have two : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [e, tmul_add, tmul_smul, ← Int.cast_smul_eq_zsmul (ZMod 2), two, zero_smul, add_zero]
  exact Submodule.mem_span_singleton_self _

/-- Proportional labels `(1,0)`, `(2,0)` at a vertex: not GKM over `ℚ`. -/
theorem not_gkm_cherryB_rat : ¬ cherryB.IsGKMPair ℚ Set.univ := by
  intro h
  refine h 1 0 0 2 1 trivial trivial trivial (by decide) (by decide) (by decide) ?_
  show (1 : ℚ) ⊗ₜ[ℤ] ((2, 0) : ℤ × ℤ) ∈ ℚ ∙ ((1 : ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ))
  have e : ((2, 0) : ℤ × ℤ) = (2 : ℤ) • (1, 0) := by decide
  rw [e, tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `(ℚ, 0)` is a GKM-pair for `cherryB`: `{≤ 0} = {0}` carries no edge. -/
theorem gkm_at_cherryB_bottom : cherryB.IsGKMPairAt ℚ 0 := by
  intro e e' x y y' _ hy hy' hyy'
  have hy : y ≤ 0 := hy
  have hy' : y' ≤ 0 := hy'
  exact absurd ((Fin.le_zero_iff.1 hy).trans (Fin.le_zero_iff.1 hy').symm) hyy'

/-- `(0, α) ∈ Z(ℙ¹)`. -/
theorem structure_p1_mem : tup 0 α1 ∈ p1.structureAlgebra ℚ := by
  intro e _ _
  show α1 ∣ 0 - α1
  exact dvd_sub (dvd_zero _) dvd_rfl

/-- `(0, 1) ∉ Z(ℙ¹)`. -/
theorem structure_p1_not_mem : tup 0 1 ∉ p1.structureAlgebra ℚ := by
  intro h
  have h' : α1 ∣ 0 - 1 := h () trivial trivial
  exact α1_not_dvd_one (by simpa using h')

/-- A moment graph without edges has `Z = ∏ S`. -/
theorem structureAlgebra_eq_top_of_isEmpty {Y V E : Type*} [AddCommGroup Y] [IsEmpty E]
    (G : MomentGraph Y V E) (T : Type*) [CommRing T] : G.structureAlgebra T = ⊤ :=
  eq_top_iff.2 fun _ _ e => isEmptyElim e

/-- `Z({0}) = ∏_{0} S` for `ℙ¹`: the edge leaves `{0}`. -/
theorem localStructure_p1_singleton (z : ({0} : Set (Fin 2)) → Sq) :
    z ∈ p1.localStructureAlgebra ℚ {0} :=
  fun _ _ ht => absurd ht (by simp [p1])

/-- Restricting `(0, α)` to `{0}` gives `0`. -/
theorem restrictLocal_p1 :
    (p1.restrictLocal ℚ (Set.subset_univ {0}) ⟨tup 0 α1, structure_p1_mem⟩).1 ⟨0, rfl⟩ = 0 :=
  rfl

/-- `1 ∈ Z` lies in degree `0`. -/
theorem localStructureGraded_one : (1 : ↥(Set.univ : Set (Fin 2)) → Sq) ∈
    p1.localStructureGraded ℚ Set.univ 0 := by
  refine Submodule.mem_inf.2 ⟨(p1.localStructureAlgebra ℚ _).one_mem, fun x _ => ?_⟩
  simp [SymmetricAlgebra.doubledGrading]

/-- `(0, α) ∈ Z` lies in degree `2`. -/
theorem localStructureGraded_alpha : tup 0 α1 ∈ p1.localStructureGraded ℚ Set.univ 2 := by
  refine Submodule.mem_inf.2 ⟨structure_p1_mem, fun x _ => ?_⟩
  obtain ⟨x, hx⟩ := x
  fin_cases x
  · simp [tup, SymmetricAlgebra.doubledGrading]
  · simp [tup, SymmetricAlgebra.doubledGrading, α1, MomentGraph.labelSym]

/-- `(0, α)` acts on the `1`-component of `∏_{Fin 2} S` by `α`. -/
theorem structureAction_p1_one :
    p1.structureAction ℚ id ⟨tup 0 α1, structure_p1_mem⟩ (fun _ => 1) 1 = α1 := by
  show tup 0 α1 ⟨1, trivial⟩ * 1 = α1
  simp [tup]

/-- `(0, α)` acts on the `0`-component by `0`. -/
theorem structureAction_p1_zero :
    p1.structureAction ℚ id ⟨tup 0 α1, structure_p1_mem⟩ (fun _ => 1) 0 = 0 := by
  show tup 0 α1 ⟨0, trivial⟩ * 1 = 0
  simp [tup]

/-- `(0, α) ∉ Z^s` for `s = 0` (`x * 0 = 0`). -/
theorem rightInvariants_p1_not_mem : tup 0 α1 ∉ p1.rightInvariants ℚ 0 := by
  intro h
  have := h.2 1
  simp [tup] at this
  exact α1_ne_zero this

/-- `Z^s = Z` for `s = 1`. -/
theorem rightInvariants_p1_one_mem : tup 0 α1 ∈ p1.rightInvariants ℚ 1 :=
  ⟨structure_p1_mem, fun x => by simp⟩

/-- No sheaf on `ℙ¹` has an injective `S → M^E` (`α` kills `M^E`). -/
theorem sheaf_no_injective (F : p1.Sheaf.{0} ℚ) (f : ModuleCat.of Sq Sq ⟶ F.edgeModule ()) :
    ¬ Function.Injective f.hom := by
  intro hf
  apply α1_ne_zero
  apply hf
  rw [map_zero, ← mul_one α1, ← smul_eq_mul, map_smul]
  exact F.label_smul () _

/-- `(0, α)` is a global section of the structure sheaf. -/
theorem globalSections_str_mem :
    (fun x => ![(0 : Sq), α1] x.1) ∈ strSheaf.globalSections := by
  intro e _ _
  show Submodule.mkQ Iα 0 = Submodule.mkQ Iα α1
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, zero_sub, neg_mem_iff]
  exact Ideal.mem_span_singleton_self _

/-- `(0, 1)` is not a global section of the structure sheaf. -/
theorem globalSections_str_not_mem :
    (fun x => ![(0 : Sq), 1] x.1) ∉ strSheaf.globalSections := by
  intro h
  have h' : Submodule.mkQ Iα 0 = Submodule.mkQ Iα 1 := h () trivial trivial
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, zero_sub,
    neg_mem_iff] at h'
  exact one_not_mem_Iα h'

/-- `Γ(M) = Z` for the structure sheaf of `ℙ¹`: a tuple is a global section iff it lies in `Z`. -/
theorem globalSections_str_iff (z : ↥(Set.univ : Set (Fin 2)) → Sq) :
    z ∈ strSheaf.globalSections ↔ z ∈ p1.structureAlgebra ℚ := by
  change (∀ e (hs : p1.src e ∈ Set.univ) (ht : p1.tgt e ∈ Set.univ), _) ↔
    ∀ e (hs : p1.src e ∈ Set.univ) (ht : p1.tgt e ∈ Set.univ), _
  refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun _ => ?_
  show Submodule.mkQ Iα _ = Submodule.mkQ Iα _ ↔ _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Ideal.mem_span_singleton]

/-- Every tuple over `{1}` is a section (no edge inside `{1}`). -/
theorem sections_str_singleton (m : (x : ({1} : Set (Fin 2))) → strSheaf.stalk x) :
    m ∈ strSheaf.sections {1} :=
  fun _ hs _ => absurd hs (by simp [p1])

/-- Restricting a section to `{1}` keeps its value at `1`. -/
theorem restrictSections_str :
    ((strSheaf.restrictSections (Set.subset_univ {1})
      ⟨_, globalSections_str_mem⟩).1 ⟨1, rfl⟩ : Sq) = α1 :=
  rfl

/-- `ρ_{0,δ0}(1) ≠ 0` for the sheaf with `ρ_1 = 0`. -/
theorem extensionMap_skew_ne_zero : skewSheaf.extensionMap 0 (1 : Sq) ≠ 0 := by
  intro h
  have h' : Submodule.mkQ Iα 1 = 0 := congrFun h ⟨(), rfl⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
  exact one_not_mem_Iα h'

/-- `M^{δ0} = 0` for the sheaf with `ρ_1 = 0`: `(1 mod α)` is not in it. -/
theorem extensionImage_skew_not_mem :
    (fun _ => (Submodule.Quotient.mk (1 : Sq) : Sq ⧸ Iα)) ∉ skewSheaf.extensionImage 0 := by
  rintro ⟨m, hm⟩
  have h' : (0 : Sq ⧸ Iα) = Submodule.Quotient.mk 1 := congrFun hm ⟨(), rfl⟩
  exact one_not_mem_Iα ((Submodule.Quotient.mk_eq_zero _).1 h'.symm)

section Affine

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The root is not in its hyperplane `H_a`. -/
theorem root_not_mem_linearHyperplane {K : Type*} [Field K] [CharZero K] [Module K M]
    [Module K N] (P : RootPairing ι K M N) (a : ι × ℤ) : P.root a.1 ∉ P.linearHyperplane a := by
  intro h
  have h2 : P.coroot' a.1 (P.root a.1) = 2 := P.root_coroot_two a.1
  rw [RootPairing.linearHyperplane, LinearMap.mem_ker, h2] at h
  norm_num at h

/-- `H_a` is the fixed hyperplane of the reflection `s_α`. -/
theorem mem_linearHyperplane_iff {K : Type*} [Field K] [CharZero K] [Module K M]
    [Module K N] (P : RootPairing ι K M N) (a : ι × ℤ) (x : M) :
    x ∈ P.linearHyperplane a ↔ P.reflection a.1 x = x := by
  rw [RootPairing.linearHyperplane, LinearMap.mem_ker, RootPairing.reflection_apply,
    sub_eq_self, smul_eq_zero, or_iff_left (P.ne_zero a.1)]

variable (P : RootPairing ι ℤ M N) (b : P.Base)

/-- `s_{α,n}(λ + mδ) = s_α λ + (m + ⟨λ, α^∨⟩ n) δ`. -/
theorem affineRootReflection_apply (a : ι × ℤ) (l : M) (m : ℤ) :
    P.affineRootReflection a (l, m) = (P.reflection a.1 l, m + P.coroot' a.1 l * a.2) := by
  have h : P.affineRootReflection a (l, m) = (l, m) - (P.coroot' a.1 l) • (P.root a.1, -a.2) :=
    rfl
  rw [h]
  ext <;> simp [RootPairing.reflection_apply]

/-- `s_{α,1} s_{α,0}` is the translation `λ + mδ ↦ λ + (m - ⟨λ, α^∨⟩) δ`. -/
theorem affineRootReflection_translation (i : ι) (l : M) (m : ℤ) :
    P.affineRootReflection (i, 1) (P.affineRootReflection (i, 0) (l, m)) =
      (l, m - P.coroot' i l) := by
  have hc : P.coroot' i (P.reflection i l) = - P.coroot' i l := by
    rw [RootPairing.reflection_apply, map_sub, map_smul, RootPairing.root_coroot'_eq_pairing,
      RootPairing.pairing_same, smul_eq_mul]
    ring
  rw [affineRootReflection_apply, affineRootReflection_apply]
  dsimp only
  rw [RootPairing.reflection_same, hc]
  ext <;> simp [sub_eq_add_neg]

/-- Every element of `Ŵ` fixes `δ`. -/
theorem affineRootWeylGroup_fixes_delta (w : (M × ℤ) ≃ₗ[ℤ] (M × ℤ))
    (hw : w ∈ P.affineRootWeylGroup) : w (0, 1) = (0, 1) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    simp [affineRootReflection_apply]
  | one => rfl
  | mul x y _ _ hx hy => rw [LinearEquiv.mul_apply, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    exact x.symm_apply_apply _

/-- `s_{α,1} ∈ Ŵ`. -/
theorem affineRootReflection_one_mem (i : ι) :
    P.affineRootReflection (i, 1) ∈ P.affineRootWeylGroup :=
  Subgroup.subset_closure ⟨(i, 1), rfl⟩

/-- `α + δ` is a positive affine root. -/
theorem isPosAffine_one (i : ι) : b.IsPosAffine (i, 1) := Or.inl one_pos

/-- `α - δ` is not a positive affine root. -/
theorem not_isPosAffine_neg_one (i : ι) : ¬ b.IsPosAffine (i, -1) := by
  rintro (h | ⟨h, -⟩) <;> norm_num at h

variable [Finite ι]

/-- `ℓ(1) = 0`: the identity inverts no positive affine root. -/
theorem affineLength_one : b.affineLength 1 = 0 := by
  have : IsEmpty {a : ι × ℤ // b.IsPosAffine a ∧ ¬ ∃ c, b.IsPosAffine c ∧
      ((P.root c.1, c.2) : M × ℤ) = ((1 : P.affineRootWeylGroup)⁻¹).1 (P.root a.1, a.2)} :=
    ⟨fun ⟨a, ha, hn⟩ => hn ⟨a, ha, rfl⟩⟩
  rw [RootPairing.Base.affineLength]
  exact Nat.card_of_isEmpty

/-- `ℓ(s_{α,0}) > 0` for `α` simple: `s_{α,0}` inverts `α`, and only roots `(β, 0)`. -/
theorem affineLength_simpleReflection_pos {i : ι} (hi : i ∈ b.support) :
    0 < b.affineLength (P.affineRootReflectionElt (i, 0)) := by
  have hs : ∀ l m, ((P.affineRootReflectionElt (i, 0))⁻¹ : P.affineRootWeylGroup).1 (l, m) =
      (P.reflection i l, m) := by
    intro l m
    show (P.affineRootReflection (i, 0))⁻¹ (l, m) = _
    rw [show (P.affineRootReflection (i, 0))⁻¹ = P.affineRootReflection (i, 0) from
      Module.reflection_inv _, affineRootReflection_apply]
    simp
  rw [RootPairing.Base.affineLength]
  have : Finite {a : ι × ℤ // b.IsPosAffine a ∧ ¬ ∃ c, b.IsPosAffine c ∧
      ((P.root c.1, c.2) : M × ℤ) =
        ((P.affineRootReflectionElt (i, 0))⁻¹ : P.affineRootWeylGroup).1 (P.root a.1, a.2)} := by
    refine Finite.of_injective (fun a => a.1.1) fun a a' h => ?_
    have h2 : ∀ a : {a : ι × ℤ // b.IsPosAffine a ∧ ¬ ∃ c, b.IsPosAffine c ∧
        ((P.root c.1, c.2) : M × ℤ) =
          ((P.affineRootReflectionElt (i, 0))⁻¹ : P.affineRootWeylGroup).1 (P.root a.1, a.2)},
        a.1.2 = 0 := by
      rintro ⟨⟨j, n⟩, hp | ⟨hn, -⟩, hn'⟩
      · exact absurd ⟨(P.reflectionPerm i j, n), Or.inl hp, by rw [hs]; simp⟩ hn'
      · exact hn
    exact Subtype.ext (Prod.ext h ((h2 a).trans (h2 a').symm))
  refine Nat.card_pos_iff.2 ⟨⟨⟨⟨i, 0⟩, Or.inr ⟨rfl, RootPairing.Base.isPos_of_mem_support hi⟩,
    ?_⟩⟩, this⟩
  rintro ⟨⟨j, n⟩, hc, he⟩
  rw [hs] at he
  obtain ⟨hj, rfl⟩ := Prod.ext_iff.1 he
  simp only [RootPairing.reflection_apply_self] at hj
  have hj' : j = P.reflectionPerm i i := P.root.injective (by simpa using hj)
  rcases hc with h | ⟨-, h⟩
  · exact lt_irrefl _ h
  · let := P.indexNeg
    subst hj'
    exact (RootPairing.Base.IsPos.neg_iff_not b i).1 h (b.isPos_of_mem_support hi)

/-- `Ĝ` has edges: for `α` simple, an edge `1 → s_{α,0}` labelled `α`. -/
theorem affineMomentGraph_exists_edge_one {i : ι} (hi : i ∈ b.support) :
    ∃ e, b.affineMomentGraph.src e = 1 ∧ b.affineMomentGraph.label e = (P.root i, 0) := by
  have hl : b.affineLength 1 < b.affineLength (P.affineRootReflectionElt (i, 0) * 1) := by
    rw [mul_one, affineLength_one]
    exact affineLength_simpleReflection_pos P b hi
  refine ⟨⟨(1, (i, 0)), Or.inr ⟨neg_zero, b.isPos_of_mem_support hi⟩,
    @lt_of_le_of_ne _ b.affineBruhatOrder _ _
      (Relation.ReflTransGen.single ⟨hl, (i, 0), rfl⟩) fun h => hl.ne (congrArg _ h)⟩,
    rfl, ?_⟩
  show ((P.root i, -0) : M × ℤ) = (P.root i, 0)
  rw [neg_zero]

/-- The Bruhat order raises the length. -/
theorem affineBruhat_length_mono {x y : P.affineRootWeylGroup}
    (h : b.affineBruhatOrder.le x y) : b.affineLength x ≤ b.affineLength y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le

/-- A Bruhat step `x → s_{α,n} x` is a relation `x ≤ s_{α,n} x`. -/
theorem affineBruhat_of_step {x y : P.affineRootWeylGroup} (h : b.affineBruhatStep x y) :
    b.affineBruhatOrder.le x y :=
  Relation.ReflTransGen.single h

/-- Every edge label of `Ĝ` is a positive affine root. -/
theorem affineMomentGraph_label_pos (e) :
    ∃ a, b.IsPosAffine a ∧ b.affineMomentGraph.label e = (P.root a.1, a.2) :=
  ⟨(e.1.2.1, -e.1.2.2), e.2.1, rfl⟩

/-- The reflection in the label of an edge sends its label to its negative. -/
theorem affineMomentGraph_reflection_label (e) :
    P.affineRootReflection e.1.2 (b.affineMomentGraph.label e) =
      -b.affineMomentGraph.label e := by
  show P.affineRootReflection e.1.2 (P.root e.1.2.1, -e.1.2.2) = -(P.root e.1.2.1, -e.1.2.2)
  rw [affineRootReflection_apply, RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same,
    RootPairing.reflection_apply_self]
  ext <;> simp
  ring

end Affine

end MomentGraphSheafSanity
