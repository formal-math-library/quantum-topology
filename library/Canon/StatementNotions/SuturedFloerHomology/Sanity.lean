import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.FurtherNotions.SuturedPaths.Grading
import Canon.Lemmas.FurtherNotions.SuturedPaths.Groups
import Canon.Lemmas.FurtherNotions.SuturedPaths.Square
import Canon.Lemmas.Sutured.ClassDomains
import Canon.Lemmas.Sutured.Orientations.Equivalent
import Canon.Lemmas.Sutured.Orientations.Nonempty
import Canon.Models.FurtherNotions.ShellGroups
import Canon.StatementNotions.SuturedFloerHomology
import Canon.Sutured.GeneratorSpinc.Sanity
import Canon.Sutured.Models.BallSpinc
import Canon.Sutured.Models.ShellDiagram
import Canon.Sutured.Models.ShellGenerators
import Canon.Sutured.Models.SolidTorusDiagram
import Canon.Sutured.Models.SolidTorusSpinc
import Canon.Sutured.Models.Stabilised.Diagram

/-!
# Tests for sutured Floer homology with its summands

Every admissible diagram has groups, for all data and every system, and they are known up to
isomorphism.  They are the homology of complexes, as the differential squares to zero.  The whole
group is the sum of the summands, all are finitely generated and equivalent systems have the same.
A summand has its relative grading.  A diagram without circles gives the integers, at the one
structure of its generator: so do the ball and the solid torus with longitudinal sutures, which has
other structures with summand zero.  The stabilised diagram of the ball gives the integers too.  The
parallel circles on the shell, not an admissible diagram, give no groups.

The discs count, with their signs: the crossed circles on the shell have two generators and two
discs from one to the other.  The groups are `ℤ ⊕ ℤ` for a system in which the signs of the discs
cancel and `ℤ/2` for one in which they add up.
-/

namespace StatementNotions.SuturedFloerHomologyTest

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' : T.Orientations}
  {A A' : ModuleCat.{0} ℤ} {B B' : γ.Spinc → ModuleCat.{0} ℤ}

/-- The groups are determined up to isomorphism by the diagram, its data and the system. -/
theorem nonempty_equiv (h : IsSuturedFloerHomology or A B) (h' : IsSuturedFloerHomology or A' B') :
    Nonempty (A ≃+ A') ∧ ∀ s, Nonempty (B s ≃+ B' s) := by
  obtain ⟨J, ⟨⟨e⟩, f⟩, ⟨e'⟩, f'⟩ := h.2.exists_and h'.2
  exact ⟨⟨e.symm.trans e'⟩, fun s => ⟨(f s).some.symm.trans (f' s).some⟩⟩

/-- `SFH(M, γ)` is the direct sum of the groups `SFH(M, γ, s)`. -/
theorem nonempty_equiv_directSum (h : IsSuturedFloerHomology or A B) :
    Nonempty (A ≃+ ⨁ s, B s) := by
  obtain ⟨J, ⟨⟨e⟩, f⟩, -⟩ := h.2.exists_and h.2
  obtain ⟨g⟩ := FarFloer.Sutured.nonempty_homology_equiv_directSum_spincHomology J or univ
    (fun _ => True) fun x s _ => by simp
  exact ⟨(e.symm.trans g).trans ((DirectSum.equivCongrLeft (Equiv.subtypeUnivEquiv fun _ =>
    trivial)).trans (DFinsupp.mapRange.addEquiv fun s => (f s).some))⟩

/-- All the groups are finitely generated. -/
theorem finite (h : IsSuturedFloerHomology or A B) :
    Module.Finite ℤ A ∧ ∀ s, Module.Finite ℤ (B s) := by
  obtain ⟨J, ⟨⟨e⟩, f⟩, -⟩ := h.2.exists_and h.2
  have := FarFloer.Sutured.finite_generator (D := D)
  have hfin : ∀ G : Set D.Generator, Module.Finite ℤ (T.homology J or G) := fun G => by
    unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
    infer_instance
  have := hfin univ
  refine ⟨Module.Finite.equiv e.toIntLinearEquiv, fun s => ?_⟩
  have : Module.Finite ℤ (T.spincHomology J or s) := hfin _
  exact Module.Finite.equiv (f s).some.toIntLinearEquiv

/-- A structure of no generator has the zero group. -/
theorem subsingleton_of_forall_not (h : IsSuturedFloerHomology or A B) {s : γ.Spinc}
    (hs : ∀ x, ¬ D.IsGeneratorSpinc x s) : Subsingleton (B s) := by
  obtain ⟨J, ⟨-, f⟩, -⟩ := h.2.exists_and h.2
  have : IsEmpty ↥{x : D.Generator | D.IsGeneratorSpinc x s} := ⟨fun x => hs x.1 x.2⟩
  have : Subsingleton (T.spincHomology J or s) := by
    unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology
      CoherentOrientation.signedHomology
    exact (Submodule.mkQ_surjective _).subsingleton
  exact (f s).some.symm.toEquiv.subsingleton

/-- The whole group is one of `(M, γ)` in the sense that leaves the diagram and the system open. -/
theorem isSFH (h : IsSuturedFloerHomology or A B) : γ.IsSFH A :=
  ⟨D, h.1, Or.inr ⟨‹_›, T, or, h.2.mono fun _ hJ => hJ.1⟩⟩

/-- Equivalent systems of orientations have the same groups. -/
theorem iff_of_areEquivalentOrientations (h : T.AreEquivalentOrientations or or') :
    IsSuturedFloerHomology or A B ↔ IsSuturedFloerHomology or' A B := by
  have key : ∀ J G, Nonempty (T.homology J or G ≃+ T.homology J or' G) :=
    h.nonempty_homology_equiv
  exact and_congr_right fun _ =>
    ⟨fun hg => hg.mono fun J hJ => ⟨⟨(key J _).some.symm.trans hJ.1.some⟩,
      fun s => ⟨(key J _).some.symm.trans (hJ.2 s).some⟩⟩,
    fun hg => hg.mono fun J hJ => ⟨⟨(key J _).some.trans hJ.1.some⟩,
      fun s => ⟨(key J _).some.trans (hJ.2 s).some⟩⟩⟩

/-- **The groups exist** on every admissible diagram, for all data and every system. -/
theorem exists_groups (hD : D.IsAdmissible) (or : T.Orientations) :
    ∃ A B, IsSuturedFloerHomology or A B := by
  obtain ⟨J₀, h⟩ := FurtherNotions.SuturedPaths.exists_path_homology_equiv hD or
  exact ⟨T.homology J₀ or univ, fun s => T.spincHomology J₀ or s, hD, h⟩

/-- **The square of the differential is zero** at generic paths, so that the groups are those of
complexes: `SFH(M, γ)` is the kernel of the differential modulo its range. -/
theorem holdsForGenericPath_comp_self (h : IsSuturedFloerHomology or A B) :
    T.HoldsForGenericPath fun J => ∃ d, d = or.signedDifferential J.1 D.IsCounted univ ∧
      d ∘ₗ d = 0 ∧ Nonempty (A ≃+ ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf _) :=
  (h.2.and (FurtherNotions.SuturedPaths.holdsForGenericPath_signedDifferential_comp_self h.1 or)).mono
    fun _ ⟨⟨⟨e⟩, _⟩, hd, _⟩ => ⟨_, rfl, hd, ⟨e.symm⟩⟩

/-- Degrees modulo `n` of the generators with structure `s`: those of the ends of a class of discs
differ by its Maslov index. -/
def IsDegree (s : γ.Spinc) {n : ℕ} (gr : D.Generator → ZMod n) : Prop :=
  ∀ x, D.IsGeneratorSpinc x s → ∀ (y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : D.SymProduct) y) (μ : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
        gr x - gr y = μ

/-- There are degrees modulo every `n` that divides the indices of the classes from a generator
with the structure to itself. -/
theorem exists_isDegree {s : γ.Spinc} {n : ℕ}
    (hn : ∀ x, D.IsGeneratorSpinc x s → ∀ (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) x) (μ : ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
          (n : ℤ) ∣ μ) :
    ∃ gr : D.Generator → ZMod n, IsDegree s gr :=
  FurtherNotions.SuturedPaths.exists_degree D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
    {x | D.IsGeneratorSpinc x s} n hn

/-- The classes of the cycles of degree `k` among the generators with structure `s`. -/
def degreePart (or : T.Orientations) (J : T.Path) (s : γ.Spinc) {n : ℕ} (gr : D.Generator → ZMod n)
    (k : ZMod n) : Submodule ℤ (T.spincHomology J or s) :=
  ((Finsupp.supported ℤ ℤ {x | gr x.1 = k}).submoduleOf (LinearMap.ker
    (or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s}))).map (Submodule.mkQ _)

/-- **The relative grading**: `SFH(M, γ, s)` is the direct sum of the classes of cycles of one
degree. -/
theorem exists_grading (h : IsSuturedFloerHomology or A B) {s : γ.Spinc} {n : ℕ}
    {gr : D.Generator → ZMod n} (hgr : IsDegree s gr) :
    T.HoldsForGenericPath fun J => ∃ e : T.spincHomology J or s ≃+ B s,
      DirectSum.IsInternal fun k =>
        (degreePart or J s gr k).map e.toIntLinearEquiv.toLinearMap := by
  refine h.2.mono fun J ⟨_, f⟩ => ⟨(f s).some, ?_⟩
  have h' : DirectSum.IsInternal (degreePart or J s gr) :=
    FurtherNotions.SuturedPaths.isInternal_degreePart_spinc or hgr J
  let E := Submodule.orderIsoMapComap (f s).some.toIntLinearEquiv
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h' ⊢
  exact ⟨h'.1.map_orderIso E, (E.map_iSup _).symm.trans ((congrArg E h'.2).trans E.map_top)⟩

/-- All generators have one structure `t`, and generic paths have the homology `G`: the groups are
`G`, at this structure, and zero at the others. -/
theorem iff_of_forall_isGeneratorSpinc {G : Type} [AddCommGroup G] (hD : D.IsAdmissible)
    [Nonempty D.Generator] {t : γ.Spinc} (ht : ∀ x, D.IsGeneratorSpinc x t)
    (hG : T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ G)) :
    IsSuturedFloerHomology or A B ↔
      Nonempty (A ≃+ G) ∧ Nonempty (B t ≃+ G) ∧ ∀ s ≠ t, Subsingleton (B s) := by
  have htu : {x : D.Generator | D.IsGeneratorSpinc x t} = univ := eq_univ_of_forall ht
  have hnot : ∀ s ≠ t, ∀ x, ¬ D.IsGeneratorSpinc x s := fun s hs x hx =>
    hs ((D.existsUnique_isGeneratorSpinc x).unique hx (ht x))
  constructor
  · intro h
    obtain ⟨J, ⟨⟨e⟩, f⟩, ⟨g⟩⟩ := h.2.exists_and hG
    obtain ⟨f⟩ := f t
    unfold SurfaceFloerData.spincHomology at f
    rw [htu] at f
    exact ⟨⟨e.symm.trans g⟩, ⟨f.symm.trans g⟩, fun s hs => subsingleton_of_forall_not h (hnot s hs)⟩
  · rintro ⟨⟨e⟩, ⟨f⟩, g⟩
    refine ⟨hD, hG.mono fun J ⟨u⟩ => ⟨⟨u.trans e.symm⟩, fun s => ?_⟩⟩
    by_cases hs : s = t
    · subst hs
      unfold SurfaceFloerData.spincHomology
      rw [htu]
      exact ⟨u.trans f.symm⟩
    · have := g s hs
      have : IsEmpty ↥{x : D.Generator | D.IsGeneratorSpinc x s} := ⟨fun x => hnot s hs x.1 x.2⟩
      have : Subsingleton (T.spincHomology J or s) := by
        unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology
          CoherentOrientation.signedHomology
        exact (Submodule.mkQ_surjective _).subsingleton
      exact ⟨AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- One generator and no counted class: the groups are `ℤ`, at the structure of the generator, and
zero at the others. -/
theorem iff_of_unique [Unique D.Generator] (hD : D.IsAdmissible)
    (hcount : ∀ x y φ, ¬ D.IsCounted x y φ) {t : γ.Spinc}
    (ht : D.IsGeneratorSpinc default t) :
    IsSuturedFloerHomology or A B ↔
      Nonempty (A ≃+ ℤ) ∧ Nonempty (B t ≃+ ℤ) ∧ ∀ s ≠ t, Subsingleton (B s) :=
  iff_of_forall_isGeneratorSpinc hD (fun x => (Unique.eq_default x).symm ▸ ht)
    (SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      FarFloer.Sutured.nonempty_homology_equiv_int_of_unique hcount J or)

instance : Nonempty Test.ballDiagram.Surface := inferInstanceAs (Nonempty ℂ)

/-- Example: the ball with one suture has the integers. -/
theorem ball (T : SurfaceFloerData (range ∘ Test.ballDiagram.lower)
    (range ∘ Test.ballDiagram.upper)) (or : T.Orientations) :
    IsSuturedFloerHomology or (ModuleCat.of ℤ ℤ) fun _ => ModuleCat.of ℤ ℤ := by
  obtain ⟨u⟩ := Test.ballDiagram.nonempty_unique_generator_of_size_eq_zero rfl
  obtain ⟨t, ht, -⟩ := Test.ballDiagram.existsUnique_isGeneratorSpinc default
  refine (iff_of_unique (Test.ballDiagram.isAdmissible_of_size_eq_zero rfl)
    (Test.ballDiagram.not_isCounted_of_size_eq_zero rfl) ht).2
      ⟨⟨AddEquiv.refl ℤ⟩, ⟨AddEquiv.refl ℤ⟩, fun s hs => absurd ?_ hs⟩
  exact Test.existsUnique_spinc_ball.unique trivial trivial

/-- The zero group is not the sutured Floer homology of the ball. -/
theorem not_ball_zero (T : SurfaceFloerData (range ∘ Test.ballDiagram.lower)
    (range ∘ Test.ballDiagram.upper)) (or : T.Orientations)
    (B : Test.ballSutured.Spinc → ModuleCat.{0} ℤ) :
    ¬ IsSuturedFloerHomology or (ModuleCat.of ℤ PUnit) B := fun h => by
  obtain ⟨⟨e⟩, -⟩ := nonempty_equiv h (ball T or)
  exact not_subsingleton ℤ (e.symm.toEquiv.subsingleton (β := PUnit))

instance : Nonempty Stabilised.diagram.Surface := ⟨Stabilised.lowerCircle 1⟩

/-- Example with a circle of each kind: the stabilised diagram of the ball has the groups of the
diagram without circles. -/
theorem stabilised (T : SurfaceFloerData (range ∘ Stabilised.diagram.lower)
    (range ∘ Stabilised.diagram.upper)) (or : T.Orientations) :
    IsSuturedFloerHomology or (ModuleCat.of ℤ ℤ) fun _ => ModuleCat.of ℤ ℤ := by
  have hc : Nat.card Stabilised.diagram.Generator = 1 := by
    rw [Test.card_generator_of_size_one Stabilised.diagram rfl]
    obtain ⟨p, hp⟩ := Stabilised.exists_inter_eq_singleton
    rw [← image_inter Stabilised.isEmbedding_inclusion.injective] at hp
    exact (Nat.card_coe_set_eq _).trans ((ncard_image_of_injective _
      Stabilised.isEmbedding_inclusion.injective).symm.trans
        ((congrArg ncard hp).trans (ncard_singleton p)))
  obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 hc
  let u : Unique Stabilised.diagram.Generator := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
  obtain ⟨t, ht, -⟩ := Stabilised.diagram.existsUnique_isGeneratorSpinc default
  refine (iff_of_unique Stabilised.isAdmissible_diagram (fun x y φ h => ?_) ht).2
    ⟨⟨AddEquiv.refl ℤ⟩, ⟨AddEquiv.refl ℤ⟩, fun s hs => absurd ?_ hs⟩
  · obtain ⟨f, hf, hcl⟩ := h.exists_isClassDomain
    refine one_ne_zero (FarFloer.Sutured.index_eq_zero_of_domain_eq_zero hcl fun p hp => ?_)
    obtain ⟨-, -, -, h0⟩ := id hcl
    refine h0 p ⟨hp, ?_⟩
    show (closure (Stabilised.inclusion '' connectedComponentIn
      (Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle))ᶜ p) ∩ _).Nonempty
    have hp' : p ∉ Manifold3.circleSet (fun _ : Fin 1 => Stabilised.lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => Stabilised.upperCircle) := hp
    simp only [Stabilised.circleSet_one] at hp' ⊢
    exact Stabilised.component_meets_boundary
      (Stabilised.isClosed_range_circles.1.union Stabilised.isClosed_range_circles.2)
      (fun _ hz => Stabilised.mul_eq_zero_of_mem subset_rfl hz) hp'
  · exact Test.existsUnique_spinc_ball.unique trivial trivial

/-- Example with several structures: on a diagram of the solid torus with two longitudinal sutures,
which has no circles, all systems give the integers, at the structure `s` of the generator, and the
zero group at a structure `t` of no generator. -/
theorem exists_int_and_zero :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D : BalancedDiagram δ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (s t : δ.Spinc), Nonempty T.Orientations ∧ (∃ x, D.IsGeneratorSpinc x s) ∧
        (∀ x, ¬ D.IsGeneratorSpinc x t) ∧
        ∀ or : T.Orientations, (∃ A B, IsSuturedFloerHomology or A B) ∧
          ∀ A B, IsSuturedFloerHomology or A B →
            Nonempty (A ≃+ ℤ) ∧ Nonempty (B s ≃+ ℤ) ∧ Subsingleton (B t) := by
  classical
  obtain ⟨D, hD, _⟩ := SolidTorusExample.exists_balancedDiagram_size_zero
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc default
  obtain ⟨t, hne⟩ : ∃ t, t ≠ s := by
    by_contra hh
    push Not at hh
    open Test SolidTorusExample in
    exact spinc_mk_plainField_ne_wrappedField ((hh _).trans (hh _).symm)
  have key := fun (or : T.Orientations) A B => iff_of_unique (or := or) (A := A) (B := B)
    (D.isAdmissible_of_size_eq_zero hD) (D.not_isCounted_of_size_eq_zero hD) hs
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, D,
    inferInstance, T, s, t, T.nonempty_orientations, ⟨_, hs⟩, fun x hx => hne
      ((D.existsUnique_isGeneratorSpinc default).unique (Unique.eq_default x ▸ hx) hs),
    fun or => ⟨⟨ModuleCat.of ℤ ℤ, fun r => if r = s then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit,
      (key _ _ _).2 ⟨⟨AddEquiv.refl ℤ⟩, ⟨?_⟩, fun r hr => ?_⟩⟩, fun A B h => ?_⟩⟩
  · rw [if_pos rfl]
    exact AddEquiv.refl ℤ
  · rw [if_neg hr]
    exact inferInstanceAs (Subsingleton PUnit)
  · obtain ⟨hA, hB, h0⟩ := (key _ _ _).1 h
    exact ⟨hA, hB, h0 t hne⟩

/-- The homology of an endomorphism of `ℤ` or of zero has no element of order two. -/
private theorem eq_zero_of_add_self {ι : Type*} [Subsingleton ι]
    (d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ))
    (q : ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
    (hq : q + q = 0) : q = 0 := by
  obtain ⟨⟨k, hk0⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨m, hm⟩ : ∃ m, d m = k + k := hq
  have hk : k = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hne
    have e1 : m x • k = k x • m := Finsupp.ext fun y => by
      rw [Subsingleton.elim y x]
      simp [mul_comm]
    have e2 : m x • d k = k x • d m :=
      (d.map_smul _ _).symm.trans ((congrArg d e1).trans (d.map_smul _ _))
    rw [LinearMap.mem_ker.1 hk0, hm] at e2
    exact hx (by simpa using (DFunLike.congr_fun e2 x).symm)
  subst hk
  exact map_zero _

/-- Two generators and the homology `ℤ/2`: the generators have one structure. -/
private theorem exists_forall_isGeneratorSpinc (hD : D.IsAdmissible)
    (hc : Nat.card D.Generator = 2)
    (hG : T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ ZMod 2)) :
    ∃ s, ∀ x, D.IsGeneratorSpinc x s := by
  classical
  by_contra hn
  obtain ⟨A, B, h⟩ := exists_groups hD or
  obtain ⟨J, ⟨⟨a⟩, f⟩, ⟨u⟩⟩ := h.2.exists_and hG
  obtain ⟨g⟩ := nonempty_equiv_directSum h
  let E : ZMod 2 ≃+ ⨁ s, B s := (u.symm.trans a).trans g
  have hB : ∀ s (b : B s), b = 0 := fun s b => by
    have : Subsingleton ↥{x : D.Generator | D.IsGeneratorSpinc x s} := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      by_contra hxy
      obtain ⟨w, -, hw⟩ := (Nat.card_eq_two_iff' x).1 hc
      refine hn ⟨s, fun z => ?_⟩
      by_cases hz : z = x
      · rw [hz]
        exact hx
      · rw [(hw z hz).trans (hw y (Ne.symm hxy)).symm]
        exact hy
    obtain ⟨v⟩ := f s
    have hb : b + b = 0 := by
      refine DirectSum.of_injective (β := fun s => (B s : Type)) s (E.symm.injective ?_)
      simp only [map_add, map_zero]
      exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    have hq : v.symm b + v.symm b = 0 := by rw [← map_add, hb, map_zero]
    exact v.symm.injective ((eq_zero_of_add_self
      (or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s}) (v.symm b) hq).trans
        (map_zero v.symm).symm)
  have : Subsingleton (⨁ s, B s) :=
    ⟨fun p q => DFinsupp.ext fun s => (hB s _).trans (hB s _).symm⟩
  exact (by decide : (0 : ZMod 2) ≠ 1) (E.injective (Subsingleton.elim _ _))

/-- **Example with a differential that is not zero**: on the shell two circles that cross twice have
two generators, of one structure `s`, and two discs from one to the other.  The groups are `ℤ ⊕ ℤ`
for a system in which the signs of the discs cancel and `ℤ/2` for one in which they add up. -/
theorem exists_prod_and_zmod_two :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D : BalancedDiagram δ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or or' : T.Orientations) (s : δ.Spinc), Nat.card D.Generator = 2 ∧
        (∀ A B, IsSuturedFloerHomology or A B ↔
          Nonempty (A ≃+ ℤ × ℤ) ∧ Nonempty (B s ≃+ ℤ × ℤ) ∧ ∀ t ≠ s, Subsingleton (B t)) ∧
        ∀ A B, IsSuturedFloerHomology or' A B ↔
          Nonempty (A ≃+ ZMod 2) ∧ Nonempty (B s ≃+ ZMod 2) ∧ ∀ t ≠ s, Subsingleton (B t) := by
  obtain ⟨T, J, or, or', h, h', ⟨e⟩, ⟨e'⟩⟩ := FurtherNotions.ShellGroups.exists_groups
  obtain ⟨s, hs⟩ := exists_forall_isGeneratorSpinc (D := FloerTheory.SuturedShellCount.crossed)
    (or := or') Shell.isAdmissible_crossed FloerTheory.SuturedShellCount.natCard_generator
    (h'.mono fun _ hJ => ⟨hJ.1.some.trans e'⟩)
  have : Nonempty FloerTheory.SuturedShellCount.crossed.Generator :=
    ⟨FloerTheory.SuturedShellCount.startGenerator⟩
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    inferInstance, T, or, or', s, FloerTheory.SuturedShellCount.natCard_generator,
    fun A B => iff_of_forall_isGeneratorSpinc Shell.isAdmissible_crossed hs
      (h.mono fun _ hJ => ⟨hJ.1.some.trans e⟩),
    fun A B => iff_of_forall_isGeneratorSpinc Shell.isAdmissible_crossed hs
      (h'.mono fun _ hJ => ⟨hJ.1.some.trans e'⟩)⟩

/-- Two parallel circles on the shell are no admissible diagram.  So their homology, which is zero,
is not the sutured Floer homology of the shell. -/
theorem exists_zero_not :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o) (D : BalancedDiagram δ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or : T.Orientations), (∀ J G, Subsingleton (T.homology J or G)) ∧
        ∀ A B, ¬ IsSuturedFloerHomology or A B := by
  let D : BalancedDiagram Shell.sutures := Shell.diagram 0 1 (by norm_num)
  have hS : Nonempty D.Surface := ⟨Shell.equatorCircle 0 1 1⟩
  have hd : ∀ s t : Circle, Shell.equatorCircle 0 1 s ≠ Shell.equatorCircle (-0) (-1) t :=
    fun s t h => by
      have := (Shell.equatorCircle_eq_neg h).2
      norm_num at this
  have he : IsEmpty D.Generator :=
    D.isEmpty_generator_of_card_lt Finset.univ ∅
      (by show (∅ : Finset (Fin 1)).card < (Finset.univ : Finset (Fin 1)).card; simp)
      fun i _ j _ => disjoint_left.2 fun w ⟨s, hs⟩ ⟨t, ht⟩ => hd s t (hs.trans ht.symm)
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, D, hS,
    T, or, fun J G => D.subsingleton_homology_of_isEmpty T J or G,
    fun A B h => Shell.not_isAdmissible_parallel one_pos h.1⟩

end

end StatementNotions.SuturedFloerHomologyTest
