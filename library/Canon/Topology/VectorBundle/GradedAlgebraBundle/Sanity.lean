/-
Tests for bundles of graded algebras.
-/
import Canon.Topology.VectorBundle.GradedAlgebraBundle
import Canon.Topology.VectorBundle.CliffordBundle
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.VectorBundle.Hom
import Canon.Lemmas.Topology.TrivializationOfSections
import Canon.Lemmas.Topology.VectorBundle.SquareRootFibre

/-!
# Tests for `Bundle.GradedAlgebraBundle`

* The laws: the degrees add, the unit is even, and every fibre is the sum of its even and odd
  parts; the product of continuous sections is continuous.
* Examples: the constant bundles with a graded algebra of finite dimension as fibre, the bundles
  `End(E)` of a graded vector bundle, the Clifford algebras of a line bundle.
* A twisted example: the bundle `ℂ[u] / (u² - z)` over the circle with `u` odd, the complexified
  Clifford algebras of the Möbius line, is a bundle of graded algebras, trivial near every point
  and not trivial over the whole circle.
* Local triviality: nearby fibres are isomorphic algebras.
* What fails: a grading which jumps, an automorphism of order `4`, the family
  `ℂ[X] / (X² - t)` over the line, whose fibre degenerates at `t = 0`.
-/

namespace Bundle.GradedAlgebraBundle

section General

variable {M : Type*} [TopologicalSpace M]
  {FA : Type*} [NormedAddCommGroup FA] [NormedSpace ℂ FA]
  {A : M → Type*} [∀ x, Ring (A x)] [∀ x, Algebra ℂ (A x)]
  [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)] [FiberBundle FA A]
  [VectorBundle ℂ FA A] (G : GradedAlgebraBundle FA A)

/-- The degrees add. -/
theorem gradeInvolution_mul_of_homogeneous (x : M) (a b : A x) (s t : ℤˣ)
    (ha : G.gradeInvolution x a = s • a) (hb : G.gradeInvolution x b = t • b) :
    G.gradeInvolution x (a * b) = (s * t) • (a * b) := by
  rw [map_mul, ha, hb, smul_mul_smul_comm]

/-- The unit is even. -/
theorem gradeInvolution_one (x : M) : G.gradeInvolution x 1 = 1 :=
  map_one _

/-- Every fibre is the direct sum of its even part and its odd part. -/
theorem existsUnique_even_add_odd (x : M) (a : A x) :
    ∃! p : A x × A x, G.gradeInvolution x p.1 = p.1 ∧ G.gradeInvolution x p.2 = -p.2 ∧
      a = p.1 + p.2 := by
  set α := G.gradeInvolution x with hα
  have hαα : ∀ v, α (α v) = v := G.gradeInvolution_gradeInvolution x
  refine ⟨((1 / 2 : ℂ) • (a + α a), (1 / 2 : ℂ) • (a - α a)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [map_smul, map_add, hαα, add_comm]
  · simp only [map_smul, map_sub, hαα, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul]
    norm_num
  · rintro ⟨u, v⟩ ⟨hu, hv, rfl⟩
    simp only at hu hv
    simp only [map_add, hu, hv, Prod.mk.injEq]
    constructor
    · rw [show u + v + (u + -v) = (2 : ℂ) • u by rw [two_smul]; abel, smul_smul]
      norm_num
    · rw [show u + v - (u + -v) = (2 : ℂ) • v by rw [two_smul]; abel, smul_smul]
      norm_num

/-- The product of two continuous sections is continuous. -/
theorem continuous_mul_sections (G : GradedAlgebraBundle FA A) {a b : ∀ x, A x}
    (ha : Continuous fun x => (⟨x, a x⟩ : TotalSpace FA A))
    (hb : Continuous fun x => (⟨x, b x⟩ : TotalSpace FA A)) :
    Continuous fun x => (⟨x, a x * b x⟩ : TotalSpace FA A) := by
  have h : Continuous fun x => (⟨x, (a x, b x)⟩ : TotalSpace (FA × FA) (A ×ᵇ A)) :=
    (FiberBundle.Prod.isInducing_diag FA A FA A).continuous_iff.2 (ha.prodMk hb)
  exact G.continuous_mul.comp h

/-- The isomorphism class of the graded algebra of the fibre is locally constant. -/
theorem eventually_nonempty_algEquiv (G : GradedAlgebraBundle FA A) (x₀ : M) :
    ∀ᶠ x in nhds x₀, Nonempty (A x₀ ≃ₐ[ℂ] A x) := by
  obtain ⟨U, hU, h₀, φ, -, -⟩ := G.exists_local_triv x₀
  exact Filter.mem_of_superset (hU.mem_nhds h₀) fun x hx => ⟨φ ⟨x, hx⟩⟩

end General

/-! ### Examples -/

/-- The constant bundle with a finite-dimensional graded algebra as fibre. -/
theorem exists_trivial (M : Type*) [TopologicalSpace M] (A₀ : Type*) [NormedRing A₀]
    [NormedAlgebra ℂ A₀] [FiniteDimensional ℂ A₀] (σ : A₀ ≃ₐ[ℂ] A₀) (hσ : ∀ a, σ (σ a) = a) :
    ∃ G : GradedAlgebraBundle A₀ (Trivial M A₀), ∀ x a, G.gradeInvolution x a = σ a := by
  have hp := (Bundle.Trivial.isInducing_toProd M A₀).continuous
  have hd := (FiberBundle.Prod.isInducing_diag A₀ (Trivial M A₀) A₀ (Trivial M A₀)).continuous
  have hs : Continuous σ := LinearMap.continuous_of_finiteDimensional σ.toLinearMap
  exact ⟨{
    gradeInvolution := fun _ => σ
    gradeInvolution_gradeInvolution := fun _ => hσ
    continuous_gradeInvolution := (Bundle.Trivial.isInducing_toProd M A₀).continuous_iff.2
      ((continuous_fst.comp hp).prodMk (hs.comp (continuous_snd.comp hp)))
    continuous_mul := by
      refine (Bundle.Trivial.isInducing_toProd M A₀).continuous_iff.2 ?_
      have h1 := continuous_snd.comp (hp.comp hd.fst)
      have h2 := continuous_snd.comp (hp.comp hd.snd)
      exact (continuous_fst.comp (hp.comp hd.fst)).prodMk (Continuous.mul h1 h2)
    continuous_one := by
      refine (Bundle.Trivial.isInducing_toProd M A₀).continuous_iff.2 ?_
      exact continuous_id.prodMk (continuous_const (y := (1 : A₀)))
    exists_local_triv := fun x₀ => ⟨Set.univ, isOpen_univ, Set.mem_univ x₀,
      fun _ => AlgEquiv.refl, fun _ _ => rfl, isHomeomorph_of_continuous_sections (fun _ => AlgEquiv.refl.toLinearEquiv) fun a =>
        (Bundle.Trivial.isInducing_toProd M A₀).continuous_iff.2
          (continuous_subtype_val.prodMk (continuous_const (y := (a : A₀))))⟩ }, fun _ _ => rfl⟩

section Endomorphisms

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W]

/-- The conjugation of the endomorphisms of `W` by an involution `P₀`. -/
private def conjAlgEquiv (P₀ : W →L[ℂ] W) (h : P₀ * P₀ = 1) : (W →L[ℂ] W) ≃ₐ[ℂ] (W →L[ℂ] W) where
  toFun a := P₀ * a * P₀
  invFun a := P₀ * a * P₀
  left_inv a := by
    simp only [mul_assoc, h, mul_one]
    rw [← mul_assoc, h, one_mul]
  right_inv a := by
    simp only [mul_assoc, h, mul_one]
    rw [← mul_assoc, h, one_mul]
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc P₀ P₀, h, one_mul]
  map_add' a b := by simp only [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, h]

variable {M : Type*} [TopologicalSpace M]
  {FE : Type*} [NormedAddCommGroup FE] [NormedSpace ℂ FE] [FiniteDimensional ℂ FE]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
  [VectorBundle ℂ FE E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- A fibrewise endomorphism continuous on the total space is a continuous section of the bundle
of endomorphisms, for a bundle of finite rank. -/
theorem continuous_section_of_continuous (P : ∀ x, E x →L[ℂ] E x)
    (hPc : Continuous fun p : TotalSpace FE E => (⟨p.proj, P p.proj p.snd⟩ : TotalSpace FE E)) :
    Continuous fun x => (⟨x, P x⟩ : TotalSpace (FE →L[ℂ] FE) fun x => E x →L[ℂ] E x) := by
  refine continuous_iff_continuousAt.2 fun x₀ =>
    (continuousAt_hom_bundle _ _).2 ⟨continuousAt_id, ?_⟩
  refine continuousAt_clm_apply.2 fun v => ?_
  set e := trivializationAt FE E x₀
  have hx : e.baseSet ∈ nhds x₀ :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt FE E x₀)
  have hs : ContinuousOn (fun x => (⟨x, e.symm x v⟩ : TotalSpace FE E)) e.baseSet :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hx, Set.mem_univ _⟩
  have h : ContinuousOn (fun x => (e ⟨x, P x (e.symm x v)⟩).2) e.baseSet :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp (hPc.comp_continuousOn hs) fun x hx => e.mem_source.2 hx)
  refine (h.continuousAt hx).congr ?_
  filter_upwards [hx] with x hx
  simp [ContinuousLinearMap.inCoordinates, e, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, hx]

omit [FiniteDimensional ℂ FE] in
/-- The composition of endomorphisms is continuous in the bundle of endomorphisms. -/
theorem continuous_comp {X : Type*} [TopologicalSpace X] {b : X → M}
    {φ ψ : ∀ t, E (b t) →L[ℂ] E (b t)}
    (hφ : Continuous fun t => (⟨b t, φ t⟩ : TotalSpace (FE →L[ℂ] FE) fun x => E x →L[ℂ] E x))
    (hψ : Continuous fun t => (⟨b t, ψ t⟩ : TotalSpace (FE →L[ℂ] FE) fun x => E x →L[ℂ] E x)) :
    Continuous fun t =>
      (⟨b t, φ t * ψ t⟩ : TotalSpace (FE →L[ℂ] FE) fun x => E x →L[ℂ] E x) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 := (continuousAt_hom_bundle _ _).1 (hφ.continuousAt (x := t₀))
  have h2 := (continuousAt_hom_bundle _ _).1 (hψ.continuousAt (x := t₀))
  refine (continuousAt_hom_bundle _ _).2 ⟨h1.1, (h1.2.mul h2.2).congr ?_⟩
  set e := trivializationAt FE E (b t₀)
  filter_upwards [h1.1.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt FE E (b t₀)))] with t ht
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  exact congrArg (fun w => e.continuousLinearMapAt ℂ (b t) (φ t w))
    (e.symmL_continuousLinearMapAt ht _)

/-- Near a point `x₀` the graded vector bundle `E` is isomorphic to the constant one: in a
chart, the average `(P x P x₀ + 1) / 2` intertwines the two involutions and is invertible near
`x₀`.  So `End(E)` is locally trivial as a bundle of graded algebras. -/
theorem exists_end_local_triv (P : ∀ x, E x →L[ℂ] E x) (hP : ∀ x, P x * P x = 1)
    (hPc : Continuous fun p : TotalSpace FE E => (⟨p.proj, P p.proj p.snd⟩ : TotalSpace FE E))
    (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ φ : ∀ x : U, (E x₀ →L[ℂ] E x₀) ≃ₐ[ℂ] (E x →L[ℂ] E x),
        (∀ (x : U) a, P x * φ x a * P x = φ x (P x₀ * a * P x₀)) ∧
          ∀ a, Continuous fun x : U =>
            (⟨x, φ x a⟩ : TotalSpace (FE →L[ℂ] FE) fun x => E x →L[ℂ] E x) := by
  have : CompleteSpace FE := FiniteDimensional.complete ℂ FE
  let e := trivializationAt FE E x₀
  let eh := trivializationAt (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x) x₀
  have he : eh.baseSet = e.baseSet := Set.inter_self _
  have h₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt FE E x₀
  let q : M → (FE →L[ℂ] FE) := fun x =>
    ContinuousLinearMap.inCoordinates FE E FE E x₀ x x₀ x (P x)
  have hq : ContinuousOn q e.baseSet := continuous_snd.comp_continuousOn
    (eh.continuousOn.comp (continuous_section_of_continuous P hPc).continuousOn
      fun x hx => eh.mem_source.2 (he ▸ hx))
  have hqq : ∀ x ∈ e.baseSet, q x * q x = 1 := fun x hx => by
    ext v
    simp only [q, ContinuousLinearMap.inCoordinates_eq hx hx, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [← ContinuousLinearMap.comp_apply (P x) (P x), ← ContinuousLinearMap.mul_def, hP]
    exact (e.continuousLinearEquivAt ℂ x hx).apply_symm_apply v
  let W : M → (FE →L[ℂ] FE) := fun x => (2 : ℂ)⁻¹ • (q x * q x₀ + 1)
  have hW : ContinuousOn W e.baseSet :=
    ((continuous_const (y := (2 : ℂ)⁻¹)).continuousOn).smul
      ((hq.mul (continuousOn_const (c := q x₀))).add (continuousOn_const (c := 1)))
  have hW₀ : W x₀ = 1 := by
    simp only [W, hqq x₀ h₀, ← two_smul ℂ (1 : FE →L[ℂ] FE), smul_smul]
    simp
  have hint : ∀ x ∈ e.baseSet, q x * W x = W x * q x₀ := fun x hx => by
    simp only [W, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul,
      ← mul_assoc, hqq x hx]
    rw [mul_assoc (q x) (q x₀), hqq x₀ h₀, mul_one, add_comm]
  let U := e.baseSet ∩ W ⁻¹' {w | IsUnit w}
  have hU : IsOpen U := hW.isOpen_inter_preimage e.open_baseSet Units.isOpen
  let L : ∀ x ∈ e.baseSet, E x ≃L[ℂ] FE := fun x hx => e.continuousLinearEquivAt ℂ x hx
  let V : U → (FE ≃L[ℂ] FE) := fun x => ContinuousLinearEquiv.ofUnit x.2.2.unit
  let T : ∀ x : U, E x₀ ≃L[ℂ] E x := fun x => ((L x₀ h₀).trans (V x)).trans (L x x.2.1).symm
  have hT : ∀ (x : U) v, P x (T x v) = T x (P x₀ v) := fun x v => by
    have h := congrArg (fun f : FE →L[ℂ] FE => f (L x₀ h₀ v)) (hint x x.2.1)
    simp only [q, ContinuousLinearMap.inCoordinates_eq x.2.1 x.2.1,
      ContinuousLinearMap.inCoordinates_eq h₀ h₀, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
    refine (L x x.2.1).injective ?_
    simp only [T, V, L, e, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] at h ⊢
    exact h
  refine ⟨U, hU, ⟨h₀, by rw [Set.mem_preimage, hW₀]; exact isUnit_one⟩,
    fun x => (T x).conjContinuousAlgEquiv.toAlgEquiv, fun x a => ?_, fun a => ?_⟩
  · ext v
    obtain ⟨v, rfl⟩ := (T x).surjective v
    simp [hT x]
  · let c : FE →L[ℂ] FE := ContinuousLinearMap.inCoordinates FE E FE E x₀ x₀ x₀ x₀ a
    have hWU : Continuous fun x : U => W x :=
      hW.comp_continuous continuous_subtype_val fun x => x.2.1
    have hinv : Continuous fun x : U => Ring.inverse (W x) :=
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
        (g := Ring.inverse) (NormedRing.inverse_continuousAt x.2.2.unit) hWU.continuousAt
    refine (eh.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk ((hWU.mul (continuous_const (y := c))).mul hinv))
      fun x => eh.mem_target.2 (he ▸ x.2.1)).congr fun x => ?_
    refine eh.injOn (eh.toOpenPartialHomeomorph.map_target (eh.mem_target.2 (he ▸ x.2.1)))
      (eh.mem_source.2 (he ▸ x.2.1)) ((eh.right_inv (eh.mem_target.2 (he ▸ x.2.1))).trans ?_)
    refine Prod.ext rfl ?_
    change _ = ContinuousLinearMap.inCoordinates FE E FE E x₀ x x₀ x _
    simp only [c, ContinuousLinearMap.inCoordinates_eq x.2.1 x.2.1,
      ContinuousLinearMap.inCoordinates_eq h₀ h₀]
    ext v
    have hv : Ring.inverse (W x) = ((x.2.2.unit⁻¹ : (FE →L[ℂ] FE)ˣ) : FE →L[ℂ] FE) := by
      rw [← Ring.inverse_unit x.2.2.unit, x.2.2.unit_spec]
    simp only [T, V, L, e, Pi.mul_apply, hv, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coe_toAlgEquiv,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl

/-- The bundle `End(E)` of a graded vector bundle `E` of finite rank, graded by the conjugation
by the grade involution of `E`. -/
theorem exists_end (P : ∀ x, E x →L[ℂ] E x) (hP : ∀ x, P x * P x = 1)
    (hPc : Continuous fun p : TotalSpace FE E => (⟨p.proj, P p.proj p.snd⟩ : TotalSpace FE E)) :
    ∃ G : GradedAlgebraBundle (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x),
      ∀ x a, G.gradeInvolution x a = P x * a * P x := by
  have hs := continuous_section_of_continuous P hPc
  have hp := FiberBundle.continuous_proj (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x)
  have hd := (FiberBundle.Prod.isInducing_diag (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x)
    (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x)).continuous
  exact ⟨{
    gradeInvolution := fun x => conjAlgEquiv (P x) (hP x)
    gradeInvolution_gradeInvolution := fun x a =>
      (conjAlgEquiv (P x) (hP x)).left_inv a
    continuous_gradeInvolution := continuous_comp (b := TotalSpace.proj)
      (continuous_comp (b := TotalSpace.proj) (hs.comp hp) continuous_id) (hs.comp hp)
    continuous_mul := continuous_comp (b := TotalSpace.proj) hd.fst hd.snd
    continuous_one := continuous_section_of_continuous (fun _ => 1) continuous_id
    exists_local_triv := fun x₀ =>
      have ⟨U, hU, h₀, φ, hφ, hc⟩ := exists_end_local_triv P hP hPc x₀
      ⟨U, hU, h₀, φ, hφ, isHomeomorph_of_continuous_sections (F := FE →L[ℂ] FE)
        (E := fun x => E x →L[ℂ] E x) (U := U) (fun x => (φ x).toLinearEquiv) hc⟩ }, fun _ _ => rfl⟩

end Endomorphisms

/-- The Clifford algebras of the trivial line bundle over the circle: the vector `1` is odd. -/
theorem exists_clifford_line :
    ∃ G : GradedAlgebraBundle (CliffordModel ℝ) (CliffordFibre (Trivial Circle ℝ)),
      ∀ z, G.gradeInvolution z (cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ)) =
        -cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ) :=
  ⟨cliffordBundle ℝ (Trivial Circle ℝ), fun _ => CliffordAlgebra.involute_ι _⟩

/-- The bundle `ℂ[u] / (u² - z)` over the circle, the complexified Clifford algebras of the
Möbius line, is a bundle of graded algebras with `u` odd. -/
theorem exists_squareRoot :
    ∃ G : GradedAlgebraBundle (ℂ × ℂ) SquareRootFibre,
      ∀ (z : Circle) (v : SquareRootFibre z),
        G.gradeInvolution z v = ((v.1, -v.2) : ℂ × ℂ) := by
  let σ : ∀ z : Circle, SquareRootFibre z ≃ₐ[ℂ] SquareRootFibre z :=
    fun z => SquareRootFibre.rescale (-1) (by ring)
  have hσ : ∀ (z : Circle) (v : SquareRootFibre z), σ z v = ((v.1, -v.2) : ℂ × ℂ) :=
    fun z v => Prod.ext rfl (neg_one_mul v.2)
  have hp := SquareRootFibre.isInducing_toCoord.continuous
  have hd := (FiberBundle.Prod.isInducing_diag (ℂ × ℂ) SquareRootFibre (ℂ × ℂ)
    SquareRootFibre).continuous
  refine ⟨{
    gradeInvolution := σ
    gradeInvolution_gradeInvolution := fun z v => by
      rw [hσ, hσ]
      exact Prod.ext rfl (neg_neg v.2)
    continuous_gradeInvolution := by
      refine SquareRootFibre.continuous_iff_toCoord.2 ?_
      refine ((continuous_fst.comp hp).prodMk ((continuous_fst.comp (continuous_snd.comp hp)).prodMk
        (continuous_snd.comp (continuous_snd.comp hp)).neg)).congr fun p => ?_
      exact congrArg (Prod.mk p.proj) (hσ p.proj p.snd).symm
    continuous_mul := by
      refine SquareRootFibre.continuous_iff_toCoord.2 ?_
      have hb := continuous_fst.comp (hp.comp hd.fst)
      have h1 := continuous_snd.comp (hp.comp hd.fst)
      have h2 := continuous_snd.comp (hp.comp hd.snd)
      refine (hb.prodMk ((((continuous_fst.comp h1).mul (continuous_fst.comp h2)).add
        (((continuous_subtype_val.comp hb).mul (continuous_snd.comp h1)).mul
          (continuous_snd.comp h2))).prodMk
        (((continuous_fst.comp h1).mul (continuous_snd.comp h2)).add
          ((continuous_snd.comp h1).mul (continuous_fst.comp h2))))).congr fun p => ?_
      exact congrArg (Prod.mk p.proj) (SquareRootFibre.mul_def p.proj p.snd.1 p.snd.2).symm
    continuous_one := by
      refine SquareRootFibre.continuous_iff_toCoord.2 ?_
      exact continuous_id.prodMk (continuous_const (y := ((1, 0) : ℂ × ℂ)))
    exists_local_triv := fun z₀ => ?_ }, hσ⟩
  obtain ⟨U, hU, h₀, φ, c, hc, hφ⟩ := SquareRootFibre.exists_continuous_rescaling z₀
  refine ⟨U, hU, h₀, φ, fun z v => ?_, ?_⟩
  · exact ((hσ z (φ z v)).trans (by rw [hφ z v])).trans
      ((Prod.ext rfl (mul_neg (c z) (v : ℂ × ℂ).2).symm :
          (((v : ℂ × ℂ).1, -(c z * (v : ℂ × ℂ).2)) : ℂ × ℂ) =
            ((v : ℂ × ℂ).1, c z * -(v : ℂ × ℂ).2)).trans
        ((hφ z (σ z₀ v)).trans (by rw [hσ z₀ v])).symm)
  · have hne : ∀ z, c z ≠ 0 := fun z hz => by
      have h := hφ z (SquareRootFibre.root z₀)
      have : φ z (SquareRootFibre.root z₀) = 0 := h.trans (Prod.ext rfl (by
        change c z * 1 = 0
        rw [hz, zero_mul]))
      exact one_ne_zero (congrArg Prod.snd ((φ z).injective (this.trans (map_zero _).symm)) :
        (1 : ℂ) = 0)
    convert SquareRootFibre.isHomeomorph_rescaling (z₀ := z₀) c hc hne using 1
    funext q
    exact Subtype.ext (congrArg (TotalSpace.mk _) (hφ q.1 q.2))

/-- Local triviality is not triviality: the bundle `ℂ[u] / (u² - z)` over the circle has no
family of isomorphisms from one fibre, over the whole circle, that commutes with the grading and
is continuous. -/
theorem squareRoot_not_globally_trivial (G : GradedAlgebraBundle (ℂ × ℂ) SquareRootFibre)
    (hG : ∀ (z : Circle) (v : SquareRootFibre z),
      G.gradeInvolution z v = ((v.1, -v.2) : ℂ × ℂ)) :
    ¬ ∃ φ : ∀ z : Circle, SquareRootFibre 1 ≃ₐ[ℂ] SquareRootFibre z,
      (∀ z a, G.gradeInvolution z (φ z a) = φ z (G.gradeInvolution 1 a)) ∧
        ∀ a, Continuous fun z => (⟨z, φ z a⟩ : TotalSpace (ℂ × ℂ) SquareRootFibre) := by
  rintro ⟨φ, hg, hc⟩
  refine SquareRootFibre.not_exists_continuous_invSqrt
    ⟨fun z => (φ z (SquareRootFibre.root 1)).2, ?_, fun z => ?_⟩
  · exact continuous_snd.comp (continuous_snd.comp
      (SquareRootFibre.isInducing_toCoord.continuous.comp (hc _)))
  · have h := hg z (SquareRootFibre.root 1)
    have hr : G.gradeInvolution 1 (SquareRootFibre.root 1) = -SquareRootFibre.root 1 :=
      (hG 1 _).trans (Prod.ext neg_zero.symm rfl)
    rw [hr, map_neg, hG] at h
    set w := φ z (SquareRootFibre.root 1) with hw
    have h1 : w.1 = -w.1 := congrArg Prod.fst h
    have h0 : w.1 = 0 := by linear_combination h1 / 2
    have h2 : w * w = algebraMap ℂ (SquareRootFibre z) ((1 : Circle) : ℂ) := by
      rw [hw, ← map_mul, SquareRootFibre.root_mul_root, AlgEquiv.commutes]
    rw [SquareRootFibre.algebraMap_def] at h2
    have h3 := congrArg Prod.fst ((SquareRootFibre.mul_def z w w).symm.trans h2)
    change w.1 * w.1 + (z : ℂ) * w.2 * w.2 = ((1 : Circle) : ℂ) at h3
    rw [h0, Circle.coe_one] at h3
    linear_combination h3

/-! ### What fails -/

/-- A grading which jumps is not one: over the line, the exchange of the two factors of
`ℂ²` at the positive points, the identity elsewhere. -/
theorem not_exists_jump :
    ¬ ∃ G : GradedAlgebraBundle (Fin 2 → ℂ) (Trivial ℝ (Fin 2 → ℂ)),
      ∀ (x : ℝ) (a : Fin 2 → ℂ), G.gradeInvolution x a = if x ≤ 0 then a else ![a 1, a 0] := by
  rintro ⟨G, hG⟩
  have hp := (Bundle.Trivial.isInducing_toProd ℝ (Fin 2 → ℂ)).continuous
  have h : Continuous fun x : ℝ => (G.gradeInvolution x (![1, 0] : Fin 2 → ℂ) : Fin 2 → ℂ) :=
    continuous_snd.comp (hp.comp (G.continuous_gradeInvolution.comp
      ((Bundle.Trivial.homeomorphProd ℝ (Fin 2 → ℂ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (![1, 0] : Fin 2 → ℂ)))))))
  have h0 : Filter.Tendsto (fun x : ℝ => (G.gradeInvolution x (![1, 0] : Fin 2 → ℂ)  : Fin 2 → ℂ) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h' := (((continuous_apply 0).comp h).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [hG 0, Function.comp_def] using h'
  have h1 : Filter.Tendsto (fun x : ℝ => (G.gradeInvolution x (![1, 0] : Fin 2 → ℂ)  : Fin 2 → ℂ) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => by
      simp [hG, not_le.2 (Set.mem_Ioi.1 hx)])
  exact one_ne_zero (tendsto_nhds_unique h0 h1)

/-- An automorphism of order `4` is not a grading: the cyclic exchange of four factors. -/
theorem not_exists_cyclic :
    ¬ ∃ G : GradedAlgebraBundle (Fin 4 → ℂ) (Trivial Unit (Fin 4 → ℂ)),
      ∀ (a : Fin 4 → ℂ) (i : Fin 4), G.gradeInvolution () a i = a (i + 1) := by
  rintro ⟨G, hG⟩
  have h := congrFun (G.gradeInvolution_gradeInvolution () (Pi.single 0 1 : Fin 4 → ℂ)) 0
  rw [hG, hG] at h
  simp at h

/-- The fibre over `t` of the family `ℂ[X] / (X² - t)`, as a vector space `ℂ × ℂ`. -/
def SquareFibre (_ : ℝ) : Type := ℂ × ℂ

noncomputable instance (t : ℝ) : CommRing (SquareFibre t) :=
  (QuadraticAlgebra.equivProd (t : ℂ) 0).symm.commRing

noncomputable instance (t : ℝ) : Algebra ℂ (SquareFibre t) :=
  (QuadraticAlgebra.equivProd (t : ℂ) 0).symm.algebra ℂ

noncomputable instance squareTotalSpace : TopologicalSpace (TotalSpace (ℂ × ℂ) SquareFibre) :=
  Trivial.topologicalSpace ℝ (ℂ × ℂ)

noncomputable instance (t : ℝ) : TopologicalSpace (SquareFibre t) :=
  inferInstanceAs (TopologicalSpace (ℂ × ℂ))

noncomputable instance squareFiberBundle : FiberBundle (ℂ × ℂ) SquareFibre :=
  Trivial.fiberBundle ℝ (ℂ × ℂ)

instance isLinear_squareFibre (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) SquareFibre))
    [he : MemTrivializationAtlas e] : e.IsLinear ℂ where
  linear _ _ := by
    obtain rfl : e = Trivial.trivialization ℝ (ℂ × ℂ) := he.out
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

instance : VectorBundle ℂ (ℂ × ℂ) SquareFibre where
  trivialization_linear' e he := isLinear_squareFibre e
  continuousOn_coordChange' e e' he he' := by
    refine (continuous_const (y := ContinuousLinearMap.id ℂ (ℂ × ℂ))).continuousOn.congr
      fun b hb => ContinuousLinearMap.ext fun v => ?_
    change e.coordChangeL ℂ e' b v = v
    rw [Trivialization.coordChangeL_apply' e e' hb]
    obtain rfl : e = Trivial.trivialization ℝ (ℂ × ℂ) := he.out
    obtain rfl : e' = Trivial.trivialization ℝ (ℂ × ℂ) := he'.out
    rfl

/-- The family `ℂ[X] / (X² - t)` over the line, with its continuous product and unit, is no
bundle of graded algebras: its fibre at `0` has a nilpotent element, the others have none. -/
theorem not_exists_squareFamily : ¬ Nonempty (GradedAlgebraBundle (ℂ × ℂ) SquareFibre) := by
  rintro ⟨G⟩
  obtain ⟨U, hU, h₀⟩ := Metric.mem_nhds_iff.1 (eventually_nonempty_algEquiv G (0 : ℝ))
  obtain ⟨φ⟩ := h₀ (show (U / 2 : ℝ) ∈ Metric.ball 0 U by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hU)]
    exact half_lt_self hU)
  let e : SquareFibre 0 := ((0, 1) : ℂ × ℂ)
  have he : e * e = 0 := by
    refine Prod.ext ?_ ?_
    · change (0 : ℂ) * 0 + ((0 : ℝ) : ℂ) * 1 * 1 = 0
      simp
    · change (0 : ℂ) * 1 + 1 * 0 + 0 * 1 * 1 = 0
      simp
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, φ e = ((a, b) : ℂ × ℂ) := ⟨_, _, rfl⟩
  have h : φ e * φ e = 0 := by rw [← map_mul, he, map_zero]
  have h1 : a * a + ((U / 2 : ℝ) : ℂ) * b * b = 0 := by
    have := congrArg Prod.fst h
    rwa [hab] at this
  have h2 : a * b + b * a + 0 * b * b = 0 := by
    have := congrArg Prod.snd h
    rwa [hab] at this
  have ht : ((U / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hU).ne'
  have hb : a = 0 ∧ b = 0 := by
    rcases mul_eq_zero.1 (show a * b = 0 by linear_combination h2 / 2) with ha | hb
    · subst ha
      simpa [hU.ne'] using h1
    · subst hb
      simpa using h1
  have : e = 0 := φ.injective (by rw [hab, hb.1, hb.2, map_zero]; rfl)
  exact one_ne_zero (congrArg Prod.snd this : (1 : ℂ) = 0)

end Bundle.GradedAlgebraBundle
