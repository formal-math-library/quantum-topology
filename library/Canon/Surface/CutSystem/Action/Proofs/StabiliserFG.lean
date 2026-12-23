/-
The stabiliser of a cut system is finitely generated.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.PuncturedClasses
import Canon.Lemmas.FundamentalGroup.InducedClasses
import Canon.Lemmas.GroupTheory.FreeGroup.ClassPermuter
import Canon.Lemmas.GroupTheory.FreeGroup.McCool
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Surface.ClosedOriented
import Canon.Surface.CutSystem.Action.Proofs.Curves

/-!
# The stabiliser of a cut system is finitely generated

Mark the fundamental group off a point lying off the curves. The automorphisms that keep the
peripheral class and permute the classes of the curves up to inverse form a finitely generated
group by McCool's theorem, and it maps onto the stabiliser.

Route: an automorphism goes to the class of any homeomorphism inducing it, well defined by the
injectivity in the theorem of Dehn, Nielsen and Baer, in place of cutting the surface open.

## Main results

* `Surface.CutSystem.fg_stabilizer`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (RepresentsLoop)

noncomputable section

namespace Surface.CutSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The stabiliser of a cut system in the mapping class group of a closed oriented surface of
positive genus is finitely generated. -/
theorem fg_stabilizer [CompactSpace S] (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    (v : CutSystem S g) :
    Group.FG (MulAction.stabilizer (HomeoMod Sg.orientation (∅ : Set S)) v) := by
  classical
  set o := Sg.orientation
  set G := homeoGroup o (∅ : Set S)
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨n, y, b, θ, R, hrealise', hclass⟩ := exists_marking_classStabilizer Sg hg
  obtain ⟨hPc, hsurj⟩ := Canon.isPathConnected_compl_point_and_surjective
    (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ y :
      y ∈ Canon.manifoldInterior 2 S)
  have := isPathConnected_iff_pathConnectedSpace.1 hPc
  let ι : C(↥({y}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  let η := (FundamentalGroup.map ι b).comp θ.toMonoidHom
  have hη : Surjective η := (hsurj b).comp θ.surjective
  -- the curves of the cut system off the point, run in both directions
  obtain ⟨x, hx, hxc, hv, hy⟩ := v.exists_smooth_notMem y
  let dir : Bool → ℝ := fun d => bif d then 1 else -1
  have hdir : ∀ d, dir d = 1 ∨ dir d = -1 := fun d => by cases d <;> simp [dir]
  let x' : Fin g → Bool → ℝ → ↥({y}ᶜ : Set S) := fun i d t =>
    ⟨(x i).toFun (dir d * t), fun h => hy (mem_iUnion.2 ⟨i, _, h⟩)⟩
  have hx'c : ∀ i d, Continuous (x' i d) := fun i d =>
    ((x i).contMDiff_toFun.continuous.comp (continuous_const.mul continuous_id)).subtype_mk _
  have hx'p : ∀ i d, Periodic (x' i d) 1 := fun i d t => Subtype.ext <| by
    show (x i).toFun (dir d * (t + 1)) = (x i).toFun (dir d * t)
    cases d
    · rw [show dir false * (t + 1) = dir false * t - 1 by simp [dir]; ring]
      exact (x i).periodic.sub_eq _
    · simpa [dir] using (x i).periodic t
  choose k hk using fun i d => exists_circleMap_of_periodic (hx'c i d) (hx'p i d)
  have hkinv : ∀ i, ∀ z, k i false z = k i true z⁻¹ := fun i z => by
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [← Circle.exp_neg, ← mul_neg, hk, hk]
    exact Subtype.ext (by simp [x', dir])
  have hrep : ∀ i, ∃ c, RepresentsLoop (θ c) (k i true) := fun i => by
    obtain ⟨q, hq⟩ := FundamentalGroup.exists_representsLoop b (k i true)
    exact ⟨θ.symm q, by rwa [θ.apply_symm_apply]⟩
  choose c hc using hrep
  have hc' : ∀ i d, RepresentsLoop (θ (bif d then c i else (c i)⁻¹)) (k i d) := fun i d => by
    cases d
    · simpa using (hc i).inv (hkinv i)
    · exact hc i
  let A := FreeGroup.classPermuter R c
  -- realisations fix the point, and those of members fix the cut system
  have hrealise : ∀ φ : MulAut (FreeGroup (Fin n × Fin 2)), IsConj (φ R) R →
      ∃ (f : S ≃ₜ S) (f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S)), f ∈ G ∧
        (∀ z, (f' z : S) = f z) ∧ f'.Induces θ.toMonoidHom φ ∧ f.Induces η φ := fun φ hφ => by
    obtain ⟨f, f', hf, -, hf', hind⟩ := hrealise' φ fun _ => hφ
    exact ⟨f, f', hf, hf', hind, hind.push (k := ι) fun z => (hf' z).symm⟩
  have hfix : ∀ φ ∈ A, ∀ (f : S ≃ₜ S) (f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S)),
      (∀ z, (f' z : S) = f z) → f'.Induces θ.toMonoidHom φ → f • v = v := by
    intro φ hφ f f' hf' hind
    refine smul_eq_self_of_forall_loopHomotopic o f hxc hv fun i => ?_
    obtain ⟨j, d, hjd⟩ : ∃ (j : Fin g) (d : Bool),
        IsConj (φ (c i)) (bif d then c j else (c j)⁻¹) :=
      (FreeGroup.exists_isConj_of_mem_classPermuter hφ i).elim fun j hj =>
        hj.elim (fun h => ⟨j, true, h⟩) fun h => ⟨j, false, h⟩
    refine ⟨j, dir d, hdir d, ?_⟩
    have h1 := hind.representsLoop (hc i)
    have h2 : RepresentsLoop (θ (φ (c i))) (k j d) :=
      (hc' j d).iff_isConj.2 (θ.toMonoidHom.map_isConj hjd.symm)
    have h3 := LoopHomotopic.of_homotopic (h1.homotopic h2)
      (γ := fun t => f' (x' i true t)) (γ' := x' j d)
      (fun t => congrArg f' (hk i true t)) (hk j d)
    have h4 := h3.comp (f := (Subtype.val : ↥({y}ᶜ : Set S) → S)) continuous_subtype_val
    simpa [Function.comp_def, hf', x', dir] using h4
  -- a mapping class is determined by an automorphism it induces
  have hone : ∀ f : G, (f : S ≃ₜ S).Induces η 1 →
      (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = 1 := by
    intro f ⟨p, hp⟩
    refine (QuotientGroup.eq_one_iff f).2 (Homeomorph.mem_isotopicToOne.2
      (isotopicThrough_homeoGroup_of_top (Sg.isOfType.isotopicThrough_one_of_conj hg f p 1
        fun a => ?_)))
    obtain ⟨z, rfl⟩ := hη a
    rw [map_one MulAut.conj]
    exact (hp z).symm
  have huniq : ∀ φ ∈ A, ∀ f f' : G, (f : S ≃ₜ S).Induces η φ → (f' : S ≃ₜ S).Induces η φ →
      (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f' := by
    intro φ hφ f f' hf hf'
    obtain ⟨h, -, hhG, -, -, hh⟩ := hrealise φ⁻¹ (inv_mem hφ : φ⁻¹ ∈ A).1
    have h1 : ∀ f : G, (f : S ≃ₜ S).Induces η φ →
        (QuotientGroup.mk (⟨h, hhG⟩ * f) : HomeoMod o (∅ : Set S)) = 1 := fun f hf => hone _ (by
      have := hh.mul hf
      rwa [inv_mul_cancel] at this)
    exact mul_left_cancel (a := (QuotientGroup.mk ⟨h, hhG⟩ : HomeoMod o (∅ : Set S)))
      ((h1 f hf).trans (h1 f' hf').symm)
  choose h h' hhG hhh' hhind hhη using fun φ : A => hrealise φ.1 φ.2.1
  let Ψ : A →* MulAction.stabilizer (HomeoMod o (∅ : Set S)) v := MonoidHom.mk'
    (fun φ => ⟨QuotientGroup.mk ⟨h φ, hhG φ⟩, MulAction.mem_stabilizer_iff.2 <| (mk_smul _ v).trans
      (hfix φ.1 φ.2 _ _ (hhh' φ) (hhind φ))⟩) fun φ ψ => Subtype.ext <|
        huniq _ (φ * ψ).2 _ (⟨h φ, hhG φ⟩ * ⟨h ψ, hhG ψ⟩) (hhη _) ((hhη φ).mul (hhη ψ))
  have : Group.FG A := FreeGroup.fg_classPermuter R c (FreeGroup.fg_classStabilizer _)
  refine Group.fg_of_surjective (f := Ψ) fun ξ => ?_
  -- every member of the stabiliser is the class of a homeomorphism that respects the curves
  obtain ⟨f, hξ⟩ := QuotientGroup.mk_surjective ξ.1
  have hfv : (f : S ≃ₜ S) • v = v := by
    rw [← mk_smul, hξ]
    exact MulAction.mem_stabilizer_iff.1 ξ.2
  obtain ⟨D, hD, hD0, hDy, hDx⟩ := exists_isotopy_mapsTo o (f : S ≃ₜ S) hxc hv hfv hy
  let u : G := ⟨D 1, mem_homeoGroup_empty
    (Manifold.Orientation.homeomorphPreserves_of_family hD hD0)⟩ * f
  obtain ⟨u', hu'⟩ := (u : S ≃ₜ S).exists_compl_singleton hDy
  obtain ⟨φ, hφ⟩ := Homeomorph.exists_induces θ u'
  have hmem : φ ∈ A := by
    refine FreeGroup.mem_classPermuter_of_forall_isConj
      (hclass _ u.2 hDy u' hu' φ hφ ()) fun i => ?_
    obtain ⟨j, hj⟩ := hDx i
    obtain ⟨ε, hε, hhom⟩ := LoopHomotopic.of_range_subset_range
      (α := fun t => u' (x' i true t)) (β := x' j true)
      (u'.continuous.comp (hx'c i true)) (fun t => congrArg u' (hx'p i true t))
      (fun t t' he => (x i).injective_mod t t' (by
        simpa [x', dir] using congrArg Subtype.val (u'.injective he)))
      (hx'c j true) (hx'p j true)
      (fun t t' he => (x j).injective_mod t t' (by
        simpa [x', dir] using congrArg Subtype.val he))
      (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := hj ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
        exact ⟨s, Subtype.ext (by simpa [x', dir, hu', u] using hs)⟩)
    obtain ⟨d, rfl⟩ : ∃ d, dir d = ε := hε.elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
    -- the homotopy of periodic curves descends to the circle
    have hcirc : ((u' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (k i true)).Homotopic
        (k j d) := by
      obtain ⟨H, hH, hH0, hH1, hHp⟩ := hhom
      let L : C(ℝ, C(I, ↥({y}ᶜ : Set S))) := ContinuousMap.curry
        ⟨fun p : ℝ × I => H ((p.2 : ℝ), p.1),
          hH.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
      obtain ⟨K, hK⟩ := exists_circleMap_of_periodic L.continuous
        (fun t => ContinuousMap.ext fun s => hHp s t)
      refine ⟨⟨⟨fun p => K p.2 p.1, (K.continuous.comp continuous_snd).eval continuous_fst⟩,
        fun z => ?_, fun z => ?_⟩⟩
      · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
        exact (DFunLike.congr_fun (hK s) 0).trans
          ((hH0 s).trans (congrArg u' (hk i true s)).symm)
      · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
        refine (DFunLike.congr_fun (hK s) 1).trans
          ((hH1 s).trans (Eq.trans ?_ (hk j d s).symm))
        exact Subtype.ext (by simp [x', dir])
    have h1 := (hφ.representsLoop (hc i)).of_homotopic hcirc
    have h2 : IsConj (φ (c i)) (bif d then c j else (c j)⁻¹) := by
      simpa using θ.symm.toMonoidHom.map_isConj (h1.isConj (hc' j d))
    cases d
    exacts [⟨j, .inr h2⟩, ⟨j, .inl h2⟩]
  refine ⟨⟨φ, hmem⟩, Subtype.ext ?_⟩
  show (QuotientGroup.mk ⟨h ⟨φ, hmem⟩, hhG ⟨φ, hmem⟩⟩ : HomeoMod o (∅ : Set S)) = ξ.1
  rw [huniq φ hmem _ u (hhη ⟨φ, hmem⟩) (hφ.push (k := ι) fun z => (hu' z).symm), ← hξ]
  exact (HomeoMod.mk_eq_mk_of_family hD hD0 fun z => rfl).symm

end Surface.CutSystem
