import Canon.Lemmas.HeegaardFloer.DifferentialDimension
import Canon.Lemmas.Sutured.CountedSpinc
import Canon.Lemmas.Sutured.HomologyEndpoints
import Canon.Lemmas.Sutured.ModTwoReduction
import Canon.Models.FloerTheory.SuturedOddCount.Count
import Canon.Models.FloerTheory.SuturedShellCount.Spinc
import Canon.Sutured.Floer.Sanity
import Canon.Sutured.FloerModTwo
import Canon.Sutured.Models.SolidTorusDiagram
import Canon.Sutured.Spinc.Sanity

/-!
# Tests for the summands of sutured Floer homology modulo two

A class of no generator gives the zero space, and a class of all generators gives the whole
homology modulo two.  On a diagram without counted disks a summand is the vector space on the
generators of its class.  For the ball the class of the field gives a line, which is everything.
For the solid torus with two longitudinal sutures one class gives a line and another gives zero.
The homology modulo two is the sum of all summands.  Disks count modulo two: on a diagram of the
shell two disks between two generators cancel, and on another one a single disk makes the summand
smaller than the complex.
-/

namespace Sutured.Test

open scoped Manifold ContDiff Topology DirectSum
open Set HeegaardFloer

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] in
/-- An isomorphism carrying one endomorphism to another carries its homology to that of the
other. -/
theorem nonempty_differentialHomology_equiv {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (δ : V →ₗ[ZMod 2] V) (δ' : V' →ₗ[ZMod 2] V')
    (e : V ≃ₗ[ZMod 2] V') (h : ∀ v, e (δ v) = δ' (e v)) :
    Nonempty (differentialHomology δ ≃ₗ[ZMod 2] differentialHomology δ') := by
  have hk : Submodule.map (e : V →ₗ[ZMod 2] V') (LinearMap.ker δ) = LinearMap.ker δ' := by
    ext c
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← h, hv, map_zero]
    · intro hc
      refine ⟨e.symm c, e.injective ?_, e.apply_symm_apply c⟩
      rw [h, e.apply_symm_apply, hc, map_zero]
  refine ⟨Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hk) ?_⟩
  ext ⟨c, hc⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, hzc⟩
    refine ⟨e w, ?_⟩
    have hec : e z = c := congrArg Subtype.val hzc
    have hw' : δ w = z := hw
    rw [← h w, hw', hec]
  · rintro ⟨w, hw⟩
    have hz : δ (e.symm c) = 0 := e.injective (by rw [h, e.apply_symm_apply, map_zero]; exact hc)
    refine ⟨⟨e.symm c, hz⟩, ⟨e.symm w, ?_⟩, Subtype.ext (e.apply_symm_apply c)⟩
    refine e.injective ?_
    rw [h, e.apply_symm_apply, hw]
    exact (e.apply_symm_apply c).symm

/-- The summand of a class of no generator is zero. -/
theorem subsingleton_spincHomologyModTwo {s : γ.Spinc}
    (hs : ∀ x, ¬ D.IsGeneratorSpinc x s) : Subsingleton (D.spincHomologyModTwo T J s) := by
  have : IsEmpty ↥{x | D.IsGeneratorSpinc x s} := ⟨fun x => hs x.1 x.2⟩
  unfold BalancedDiagram.spincHomologyModTwo BalancedDiagram.homologyModTwoOn differentialHomology
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The summand of a class of all generators is the whole homology modulo two. -/
theorem nonempty_spincHomologyModTwo_equiv {s : γ.Spinc}
    (hs : ∀ x, D.IsGeneratorSpinc x s) :
    Nonempty (D.spincHomologyModTwo T J s ≃ₗ[ZMod 2] D.homologyModTwo T J) := by
  unfold BalancedDiagram.spincHomologyModTwo BalancedDiagram.homologyModTwoOn
    BalancedDiagram.homologyModTwo
  let ε : ↥{x | D.IsGeneratorSpinc x s} ≃ D.Generator := Equiv.subtypeUnivEquiv hs
  refine nonempty_differentialHomology_equiv _ _ (Finsupp.domLCongr ε) fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a b =>
    rw [Finsupp.linearCombination_single, map_smul, Finsupp.domLCongr_single,
      Finsupp.linearCombination_single]
    congr 1
    rw [← finsum_comp_equiv ε]
    refine ((Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) ε).toAddEquiv.map_finsum _).trans ?_
    exact finsum_congr fun y => Finsupp.domLCongr_single (R := ZMod 2) ε y _

/-- Without counted disks the summand is the vector space on the generators of the class. -/
theorem nonempty_spincHomologyModTwo_equiv_finsupp {s : γ.Spinc}
    (h : ∀ x y φ, ¬ D.IsCounted x y φ) :
    Nonempty (D.spincHomologyModTwo T J s ≃ₗ[ZMod 2]
      ({x : D.Generator // D.IsGeneratorSpinc x s} →₀ ZMod 2)) := by
  have h0 : (fun x : ↥{x | D.IsGeneratorSpinc x s} =>
      ∑ᶠ y : ↥{x | D.IsGeneratorSpinc x s}, Finsupp.single y
        (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          ((x : D.Generator) : D.SymProduct) ((y : D.Generator) : D.SymProduct)
          (D.IsCounted x y))) = 0 := by
    funext x
    have : ∀ y : ↥{x | D.IsGeneratorSpinc x s}, diskCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) J.1 ((x : D.Generator) : D.SymProduct)
          ((y : D.Generator) : D.SymProduct) (D.IsCounted x y) = 0 := fun y =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h x y φ hφ.2
    simp [this]
  unfold BalancedDiagram.spincHomologyModTwo BalancedDiagram.homologyModTwoOn differentialHomology
  rw [h0, Finsupp.linearCombination_zero]
  exact ⟨(Submodule.quotEquivOfEqBot _ (by simp [LinearMap.range_zero, Submodule.comap_bot])).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩

/-- The summand is the integral one's complex reduced modulo two wherever the counted classes have
finitely many disks, all with signs. -/
theorem nonempty_spincHomologyModTwo_equiv_reduction (or : T.Orientations) (s : γ.Spinc)
    (hφ : ∀ x y : D.Generator, {φ | D.IsCounted x y φ ∧ (unparametrizedModuli
      𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y φ).Nonempty}.Finite)
    (hO : ∀ (x y : D.Generator) φ, D.IsCounted x y φ → (unparametrizedModuli
      𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y φ).Finite)
    (hs : ∀ (x y : D.Generator) φ, D.IsCounted x y φ → ∀ O ∈ unparametrizedModuli
      𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y φ, or.diskSign J.1 φ O = 1 ∨ or.diskSign J.1 φ O = -1) :
    Nonempty (D.spincHomologyModTwo T J s ≃ₗ[ZMod 2] differentialHomology
      (Finsupp.linearCombination (ZMod 2) fun x : ↥{x | D.IsGeneratorSpinc x s} =>
        ∑ᶠ y : ↥{x | D.IsGeneratorSpinc x s}, Finsupp.single y
          ((or.signedCount J.1 x.1 y.1 (D.IsCounted x.1 y.1) : ℤ) : ZMod 2))) := by
  have e : (fun x : ↥{x | D.IsGeneratorSpinc x s} =>
      ∑ᶠ y : ↥{x | D.IsGeneratorSpinc x s}, Finsupp.single y
        ((or.signedCount J.1 x.1 y.1 (D.IsCounted x.1 y.1) : ℤ) : ZMod 2)) =
      fun x : ↥{x | D.IsGeneratorSpinc x s} =>
        ∑ᶠ y : ↥{x | D.IsGeneratorSpinc x s}, Finsupp.single y
          (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
            (x.1 : D.SymProduct) y.1 (D.IsCounted x.1 y.1)) :=
    funext fun x => finsum_congr fun y => congrArg _
      (CoherentOrientation.intCast_signedCount_eq_diskCount or J.1 x.1 y.1 (D.IsCounted x.1 y.1)
        (fun φ h => (h.1 1).2 rfl) (hφ x.1 y.1) (hO x.1 y.1) (hs x.1 y.1))
  unfold BalancedDiagram.spincHomologyModTwo BalancedDiagram.homologyModTwoOn
  rw [e]
  exact ⟨LinearEquiv.refl _ _⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] in
/-- A chain map gives a map of the homologies, and sends the class of a cycle to that of its
image. -/
theorem exists_differentialHomology_map {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V'] (δ : V →ₗ[ZMod 2] V) (δ' : V' →ₗ[ZMod 2] V')
    (f : V →ₗ[ZMod 2] V') (h : ∀ v, f (δ v) = δ' (f v)) :
    ∃ H : differentialHomology δ →ₗ[ZMod 2] differentialHomology δ',
      ∀ (v : ↥(LinearMap.ker δ)) (hv : δ' (f v) = 0),
        H (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨f v, hv⟩ := by
  have hk : ∀ v ∈ LinearMap.ker δ, f v ∈ LinearMap.ker δ' := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← h, hv, map_zero]
  refine ⟨Submodule.mapQ _ _ (f.restrict hk) ?_, fun v hv => rfl⟩
  rintro v ⟨w, hw⟩
  exact ⟨f w, by rw [← h]; exact congrArg f hw⟩

/-- The decomposition along `Spin^c` structures: every generator has one class, so where no disks
are counted between different classes the homology modulo two is the sum of the summands. -/
theorem nonempty_homologyModTwo_equiv_directSum
    (h0 : ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → ¬ D.IsGeneratorSpinc y s →
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y) = 0) :
    Nonempty ((⨁ s : γ.Spinc, D.spincHomologyModTwo T J s) ≃ₗ[ZMod 2] D.homologyModTwo T J) := by
  classical
  have := finite_generator D
  have : Fintype D.Generator := Fintype.ofFinite _
  choose c hc huniq using D.existsUnique_isGeneratorSpinc
  set n : D.Generator → D.Generator → ZMod 2 := fun x y =>
    diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)
  let G : γ.Spinc → Set D.Generator := fun s => {x | D.IsGeneratorSpinc x s}
  let δ : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (n x y)
  let δs : ∀ s, (↥(G s) →₀ ZMod 2) →ₗ[ZMod 2] (↥(G s) →₀ ZMod 2) := fun s =>
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y : ↥(G s), Finsupp.single y (n x y)
  have coe_finsum : ∀ {ι : Type} [Finite ι] (f : ι → ZMod 2) (z : ι),
      (∑ᶠ y, Finsupp.single y (f y)) z = f z := by
    intro ι _ f z
    have : Fintype ι := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  let i : ∀ s, (↥(G s) →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) := fun s =>
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val
  let p : ∀ s, (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (↥(G s) →₀ ZMod 2) := fun s =>
    { toFun := fun v => v.subtypeDomain (· ∈ G s)
      map_add' := fun _ _ => Finsupp.subtypeDomain_add
      map_smul' := fun _ _ => Finsupp.ext fun _ => rfl }
  have hi : ∀ s v z, i s v z = if h : z ∈ G s then v ⟨z, h⟩ else 0 := fun s v z => by
    split_ifs with h
    · exact Finsupp.mapDomain_apply Subtype.val_injective v ⟨z, h⟩
    · exact Finsupp.mapDomain_of_notMem_range v z (by simpa using h)
  have hiδ : ∀ s v, i s (δs s v) = δ (i s v) := fun s => LinearMap.congr_fun
    (f := i s ∘ₗ δs s) (g := δ ∘ₗ i s) <| Finsupp.lhom_ext fun x a => Finsupp.ext fun z => by
      simp only [LinearMap.comp_apply, δs, δ, Finsupp.linearCombination_single, hi]
      rw [show i s (Finsupp.single x a) = Finsupp.single x.1 a from Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, Finsupp.smul_apply, coe_finsum]
      split_ifs with h
      · rw [Finsupp.smul_apply, coe_finsum]
      · rw [show n x.1 z = 0 from h0 x.1 z s x.2 h, smul_zero]
  have hpδ : ∀ s v, p s (δ v) = δs s (p s v) := fun s => LinearMap.congr_fun
    (f := p s ∘ₗ δ) (g := δs s ∘ₗ p s) <| Finsupp.lhom_ext fun x a => Finsupp.ext fun z => by
      simp only [LinearMap.comp_apply, δ, Finsupp.linearCombination_single]
      show (a • ∑ᶠ y, Finsupp.single y (n x y)) z.1 = _
      rw [Finsupp.smul_apply, coe_finsum]
      by_cases h : x ∈ G s
      · have e : p s (Finsupp.single x a) = Finsupp.single ⟨x, h⟩ a := Finsupp.ext fun w => by
          show Finsupp.single x a w.1 = _
          simp [Finsupp.single_apply, Subtype.ext_iff]
        rw [e]
        simp [δs, coe_finsum]
      · have e : p s (Finsupp.single x a) = 0 := Finsupp.ext fun w => by
          show Finsupp.single x a w.1 = 0
          exact Finsupp.single_eq_of_ne fun hw => h (hw ▸ w.2)
        rw [e, map_zero, Finsupp.zero_apply, show n x z.1 = 0 from
          h0 x z.1 (c x) (hc x) (fun hz => h (by
            rw [show s = c x from (huniq z.1 s z.2).trans (huniq z.1 (c x) hz).symm]
            exact hc x)), smul_zero]
  choose I hI using fun s => exists_differentialHomology_map (δs s) δ (i s) (hiδ s)
  choose P hP using fun s => exists_differentialHomology_map δ (δs s) (p s) (hpδ s)
  have hPI : ∀ s t (ξ : differentialHomology (δs t)),
      P s (I t ξ) = if h : t = s then h ▸ ξ else 0 := by
    intro s t ξ
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    rw [LinearMap.mem_ker] at hv
    have hv' : δ (i t v) = 0 := by rw [← hiδ, hv, map_zero]
    have hw : δs s (p s (i t v)) = 0 := by rw [← hpδ, hv', map_zero]
    rw [hI t ⟨v, hv⟩ hv', hP s ⟨i t v, hv'⟩ hw]
    split_ifs with h
    · subst h
      refine congrArg Submodule.Quotient.mk (Subtype.ext (Finsupp.ext fun z => ?_))
      show i t v z.1 = v z
      rw [hi, dif_pos z.2]
    · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      refine (Subtype.ext (Finsupp.ext fun z => ?_) :
        (⟨p s (i t v), hw⟩ : ↥(LinearMap.ker (δs s))) = 0) ▸ zero_mem _
      show i t v z.1 = 0
      rw [hi, dif_neg fun hz : z.1 ∈ G t => h ((huniq z.1 t hz).trans (huniq z.1 s z.2).symm)]
  let Φ : (⨁ s, differentialHomology (δs s)) →ₗ[ZMod 2] differentialHomology δ :=
    DirectSum.toModule (ZMod 2) _ _ I
  refine ⟨(LinearEquiv.ofBijective Φ ⟨?_, ?_⟩ :)⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun ξ hξ => DirectSum.ext_component (ZMod 2) fun s => ?_
    have : (P s).comp Φ = DirectSum.component (ZMod 2) _ _ s :=
      DirectSum.linearMap_ext _ fun t => LinearMap.ext fun η => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof, hPI,
          LinearMap.comp_apply, DirectSum.component.of]
    rw [← this, LinearMap.comp_apply, hξ, map_zero, map_zero]
  · intro η
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ η
    rw [LinearMap.mem_ker] at hv
    have hv' : ∀ s, δs s (p s v) = 0 := fun s => by rw [← hpδ, hv, map_zero]
    refine ⟨∑ s ∈ Finset.univ.image c,
      DirectSum.lof (ZMod 2) _ _ s (Submodule.Quotient.mk ⟨p s v, hv' s⟩), ?_⟩
    have hip : ∀ s, δ (i s (p s v)) = 0 := fun s => by rw [← hiδ, hv', map_zero]
    rw [map_sum, Finset.sum_congr rfl fun s _ =>
      (DirectSum.toModule_lof (ZMod 2) (φ := I) s _).trans (hI s ⟨p s v, hv' s⟩ (hip s))]
    refine (map_sum (Submodule.mkQ _)
      (fun s => (⟨i s (p s v), hip s⟩ : ↥(LinearMap.ker δ))) _).symm.trans
      (congrArg Submodule.Quotient.mk (Subtype.ext (Finsupp.ext fun z => ?_)))
    rw [AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (c z) (fun s _ hs => by
      rw [hi, dif_neg fun hz : z ∈ G s => hs (huniq z s hz)]) (fun h => absurd
        (Finset.mem_image_of_mem c (Finset.mem_univ z)) h), hi,
      dif_pos (show z ∈ G (c z) from hc z)]
    rfl

omit [Nonempty D.Surface] T J in
/-- A counted disk joins generators of one class. -/
theorem isGeneratorSpinc_iff_of_diskCount_ne_zero [Nonempty D.Surface]
    {T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)} {J : T.Path}
    {x y : D.Generator} (h : diskCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y) ≠ 0)
    (s : γ.Spinc) : D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s := by
  classical
  by_contra hs
  exact h (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ =>
    hs (BalancedDiagram.IsCounted.isGeneratorSpinc_iff hφ.2 s))

/-- **The homology modulo two is the sum of the summands** of all `Spin^c` structures. -/
theorem nonempty_directSum_spincHomologyModTwo_equiv :
    Nonempty ((⨁ s : γ.Spinc, D.spincHomologyModTwo T J s) ≃ₗ[ZMod 2] D.homologyModTwo T J) :=
  nonempty_homologyModTwo_equiv_directSum D T J fun _ _ s hx hy =>
    by_contra fun h => hy ((isGeneratorSpinc_iff_of_diskCount_ne_zero D h s).1 hx)

/-- Example: the summand of the class of the field of the ball is a line. -/
theorem finrank_spincHomologyModTwo_ball (J : ballFloerData.Path) :
    Module.finrank (ZMod 2) (ballDiagram.spincHomologyModTwo ballFloerData J ballSpinc) = 1 := by
  obtain ⟨e⟩ := nonempty_spincHomologyModTwo_equiv ballDiagram ballFloerData J
    (s := ballSpinc) fun x => (isGeneratorSpinc_iff x _).2 rfl
  exact e.finrank_eq.trans (finrank_homologyModTwo J)

/-- Example: for the ball the homology modulo two is the sum of its summands. -/
theorem nonempty_directSum_spincHomologyModTwo_ball (J : ballFloerData.Path) :
    Nonempty ((⨁ s : ballSutured.Spinc, ballDiagram.spincHomologyModTwo ballFloerData J s)
      ≃ₗ[ZMod 2] ballDiagram.homologyModTwo ballFloerData J) :=
  nonempty_homologyModTwo_equiv_directSum ballDiagram ballFloerData J
    fun x y s hx hy => absurd ((isGeneratorSpinc_iff y s).2 ((isGeneratorSpinc_iff x s).1 hx)) hy

/-- Example: a generator of class `s` without counted disks gives a line in the summand of `s`. -/
theorem exists_spincHomologyModTwo_line :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (s : δ.Spinc),
      Subsingleton D.Generator ∧ (∀ x, D.IsGeneratorSpinc x s) ∧
        (∀ x y φ, ¬ D.IsCounted x y φ) ∧
          Module.finrank (ZMod 2) (D.spincHomologyModTwo T J s) = 1 :=
  ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    inferInstance, ballFloerData, ⟨_, complexStructurePath_mem_paths⟩, ballSpinc, inferInstance,
    fun x => (isGeneratorSpinc_iff x _).2 rfl, not_isCounted,
    finrank_spincHomologyModTwo_ball _⟩

/-- Example: the complex on no generators has no homology, although there is a generator and no
counted disk. -/
theorem exists_homologyModTwoOn_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path),
      Nonempty D.Generator ∧ (∀ x y φ, ¬ D.IsCounted x y φ) ∧
        Subsingleton (D.homologyModTwoOn T J ∅) := by
  refine ⟨Manifold.ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.ClosedBall.orientation 3, ballSutured, ballDiagram,
    inferInstance, ballFloerData, ⟨_, complexStructurePath_mem_paths⟩, ⟨ballGenerator⟩,
    not_isCounted, ?_⟩
  unfold BalancedDiagram.homologyModTwoOn differentialHomology
  exact (Submodule.mkQ_surjective _).subsingleton

/-- Example: on the solid torus with two longitudinal sutures, which has different classes, the
class of the only generator of a diagram without circles gives a line and another class gives
zero. -/
theorem exists_spincHomologyModTwo_classes :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (s s' : δ.Spinc),
      Nonempty D.Generator ∧ (∀ x y φ, ¬ D.IsCounted x y φ) ∧
        Module.finrank (ZMod 2) (D.spincHomologyModTwo T J s) = 1 ∧
          Subsingleton (D.spincHomologyModTwo T J s') := by
  obtain ⟨D, hD, hS⟩ := SolidTorusExample.exists_balancedDiagram_size_zero
  obtain ⟨T⟩ := nonempty_surfaceFloerData D
  obtain ⟨J, -⟩ := exists_path_of_holdsForGenericPath T (holdsForGenericPath_true T)
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  obtain ⟨s, hs, huniq⟩ := D.existsUnique_isGeneratorSpinc (default : D.Generator)
  obtain ⟨s', hne⟩ : ∃ s', s' ≠ s := by
    by_contra hh
    push Not at hh
    exact spinc_mk_plainField_ne_wrappedField ((hh _).trans (hh _).symm)
  obtain ⟨e⟩ := nonempty_spincHomologyModTwo_equiv_finsupp D T J (s := s)
    (D.not_isCounted_of_size_eq_zero hD)
  have : Unique {x : D.Generator // D.IsGeneratorSpinc x s} :=
    ⟨⟨⟨default, hs⟩⟩, fun x => Subtype.ext (Unique.eq_default x.1)⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, D,
    hS, T, J, s, s', ⟨default⟩, D.not_isCounted_of_size_eq_zero hD, ?_,
    subsingleton_spincHomologyModTwo D T J fun x hx => hne (huniq s' (Unique.eq_default x ▸ hx))⟩
  exact (e.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)).finrank_eq.trans
    (Module.finrank_self _)

/-- Example: two disks cancel.  On a diagram of the shell with two generators, both of the class
`s`, two classes from one generator to the other are counted and each has one disk.  So the
differential is zero and the summand has dimension two. -/
theorem exists_spincHomologyModTwo_cancelling :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (s : δ.Spinc) (x y : D.Generator)
      (φ φ' : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        (x : D.SymProduct) y),
      φ ≠ φ' ∧ (∀ ψ ∈ ({φ, φ'} : Set _), D.IsCounted x y ψ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y ψ).ncard = 1) ∧
      D.IsGeneratorSpinc x s ∧ D.IsGeneratorSpinc y s ∧
      Nat.card ↥{z | D.IsGeneratorSpinc z s} = 2 ∧
      Module.finrank (ZMod 2) (D.spincHomologyModTwo T J s) = 2 := by
  obtain ⟨T⟩ := FloerTheory.SuturedShellCount.crossed.nonempty_surfaceFloerData
  obtain ⟨s, hs⟩ := FloerTheory.SuturedShellCount.exists_spinc
  let J : T.Path := ⟨_, FloerTheory.SuturedShellCount.complexStructurePath_mem_paths T⟩
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, FloerTheory.SuturedShellCount.crossed, inferInstance, T, J, s,
    FloerTheory.SuturedShellCount.startGenerator, FloerTheory.SuturedShellCount.finishGenerator,
    FloerTheory.SuturedShellCount.bigonClass false, FloerTheory.SuturedShellCount.bigonClass true,
    FloerTheory.SuturedShellCount.bigonClass_ne, ?_, hs _, hs _, ?_,
    FloerTheory.SuturedShellCount.finrank_spincHomologyModTwo J hs rfl⟩
  · rintro ψ (rfl | rfl)
    exacts [⟨FloerTheory.SuturedShellCount.isCounted_bigonClass false,
        FloerTheory.SuturedShellCount.ncard_unparametrizedModuli_crossed T J rfl false⟩,
      ⟨FloerTheory.SuturedShellCount.isCounted_bigonClass true,
        FloerTheory.SuturedShellCount.ncard_unparametrizedModuli_crossed T J rfl true⟩]
  · rw [FloerTheory.SuturedShellCount.setOf_isGeneratorSpinc hs, Nat.card_univ,
      FloerTheory.SuturedShellCount.natCard_generator]

/-- Example: a disk that does not cancel.  On a diagram of the shell with four generators the
number of counted disks from one to another is odd, so the summand of their class has fewer
dimensions than the class has generators. -/
theorem exists_finrank_spincHomologyModTwo_lt :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (δ : SuturedManifold o)
      (D : BalancedDiagram δ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) (J : T.Path)
      (s : δ.Spinc) (x y : D.Generator), D.IsGeneratorSpinc x s ∧ D.IsGeneratorSpinc y s ∧
      diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J.1
        (x : D.SymProduct) y (D.IsCounted x y) = 1 ∧
      Module.finrank (ZMod 2) (D.spincHomologyModTwo T J s) <
        Nat.card ↥{z | D.IsGeneratorSpinc z s} := by
  obtain ⟨T, J, h, -⟩ := FloerTheory.SuturedOddCount.exists_finrank_homologyModTwo_lt
  obtain ⟨s, hs, -⟩ := FloerTheory.SuturedOddCount.diagram.existsUnique_isGeneratorSpinc
    FloerTheory.SuturedOddCount.fromGenerator
  have hs' := (isGeneratorSpinc_iff_of_diskCount_ne_zero FloerTheory.SuturedOddCount.diagram
    (h ▸ one_ne_zero) s).1 hs
  have := finite_generator FloerTheory.SuturedOddCount.diagram
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Shell.sutures, FloerTheory.SuturedOddCount.diagram, inferInstance, T, J, s, _, _, hs, hs', h,
    finrank_differentialHomology_lt fun h0 => one_ne_zero (h.symm.trans ?_)⟩
  exact linearCombination_finsum_single_eq_zero_iff.1 h0 ⟨_, hs⟩ ⟨_, hs'⟩

end

end Sutured.Test
